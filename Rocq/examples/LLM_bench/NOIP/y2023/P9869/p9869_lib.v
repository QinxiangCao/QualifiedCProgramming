From Stdlib Require Import ZArith List Sorting.Permutation.
From AUXLib Require Import ListLib.
From SumLib Require Import ZRange.
Import ListNotations.
Local Open Scope Z_scope.

(* Variables are 1-based. Zero, n+1 and -(n+1) encode the three
   constants; signed variable indices read or negate the current value. *)
Definition OperandValue (n : Z) (values : list Z) (operand : Z) : Z :=
  if operand =? 0 then 0
  else if operand =? n + 1 then 1
  else if operand =? - (n + 1) then -1
  else if operand <? 0 then - Znth (-operand) values 0
  else Znth operand values 0.

Definition RunAssignments (n : Z)
    (destinations operands : list Z) (through : Z) (initial : list Z) : list Z :=
  fold_left
    (fun current step =>
       replace_Znth (Znth step destinations 0)
         (OperandValue n current (Znth step operands 0)) current)
    (Zrange 0 through) initial.

Definition ThreeValued (n : Z) (values : list Z) : Prop :=
  Zlength values = n + 1 /\
  forall index, 1 <= index <= n -> -1 <= Znth index values 0 <= 1.

Definition UnknownCount (n : Z) (values : list Z) : Z :=
  Zlength (filter (fun index => Znth index values 0 =? 0)
                  (Zrange 1 (n + 1))).

(* The objective mentions sequential executions and fixed points, independent
   of how the program computes the optimum. *)
Definition MinimumUnknownFixedPoint (n statement_count : Z)
    (destinations operands : list Z) (answer : Z) : Prop :=
  (exists initial,
     ThreeValued n initial /\
     RunAssignments n destinations operands statement_count initial = initial /\
     UnknownCount n initial = answer) /\
  (forall initial, ThreeValued n initial ->
     RunAssignments n destinations operands statement_count initial = initial ->
     answer <= UnknownCount n initial).

(* A compiled expression has the same value as the corresponding variable
   after executing the designated prefix from any valid initial valuation. *)
Definition RepresentsAssignments (n through : Z)
    (destinations operands expressions : list Z) : Prop :=
  forall initial, ThreeValued n initial ->
    forall index, 1 <= index <= n ->
      OperandValue n initial (Znth index expressions 0) =
      Znth index (RunAssignments n destinations operands through initial) 0.

Definition ExpressionFixedPoint (n : Z)
    (expressions values : list Z) : Prop :=
  ThreeValued n values /\
  forall index, 1 <= index <= n ->
    Znth index values 0 = OperandValue n values (Znth index expressions 0).

Definition ForcedUnknown (n : Z) (expressions : list Z) (index : Z) : Prop :=
  forall values, ExpressionFixedPoint n expressions values ->
    Znth index values 0 = 0.

(* Nonnegative status records the mathematical classification of a node. *)
Definition ClassifiedVariables (n : Z) (expressions states : list Z) : Prop :=
  forall index, 1 <= index <= n ->
    0 <= Znth index states (-1) ->
    (Znth index states (-1) = 1 <-> ForcedUnknown n expressions index).

Definition ClassifiedUnknownCount (n : Z) (states : list Z) : Z :=
  Zlength (filter (fun index => Znth index states (-1) =? 1)
                  (Zrange 1 (n + 1))).

Definition NegationsAlong (expressions path : list Z) (depth : Z) : Z :=
  Zlength (filter (fun index => Znth (Znth index path 0) expressions 0 <? 0)
                  (Zrange 0 depth)) mod 2.

(* The path stores distinct variables in dependency order; the visit tag is
   the parity before following that variable's outgoing dependency edge. *)
Definition CurrentDependencyWalk (n start vertex depth parity : Z)
    (expressions states path : list Z) : Prop :=
  (depth = 0 -> vertex = start) /\
  (0 < depth -> Znth 0 path 0 = start) /\
  NoDup (sublist 0 depth path) /\
  parity = NegationsAlong expressions path depth /\
  (forall index, 0 <= index < depth ->
     let node := Znth index path 0 in
     1 <= node <= n /\
     Znth node states (-1) = -2 - NegationsAlong expressions path index /\
     Z.abs (Znth node expressions 0) =
       if index + 1 <? depth then Znth (index + 1) path 0 else vertex) /\
  (forall node, 1 <= node <= n ->
     Znth node states (-1) < -1 -> In node (sublist 0 depth path)).

(* After walk classification, each outstanding stack entry has the chosen
   forcedness. Entries outside the outstanding prefix carry no visit tags. *)
Definition UnwindingClassification (n depth flag : Z)
    (expressions states path : list Z) : Prop :=
  NoDup (sublist 0 depth path) /\
  (forall index, 0 <= index < depth ->
     let node := Znth index path 0 in
     1 <= node <= n /\
     Znth node states (-1) < -1 /\
     (flag = 1 <-> ForcedUnknown n expressions node)) /\
  (forall node, 1 <= node <= n ->
     Znth node states (-1) < -1 -> In node (sublist 0 depth path)).
Require Import Stdlib.micromega.Lia.
Require Import Stdlib.Arith.PeanoNat.

Lemma OperandValue_self : forall n values index,
  1 <= index <= n ->
  OperandValue n values index = Znth index values 0.
Proof.
  intros n values index Hrange.
  unfold OperandValue.
  destruct (index =? 0) eqn:H0; [rewrite Z.eqb_eq in H0; lia | rewrite Z.eqb_neq in H0].
  destruct (index =? n + 1) eqn:Hn; [rewrite Z.eqb_eq in Hn; lia | rewrite Z.eqb_neq in Hn].
  destruct (index =? - (n + 1)) eqn:Hneg; [rewrite Z.eqb_eq in Hneg; lia | rewrite Z.eqb_neq in Hneg].
  destruct (index <? 0) eqn:Hlt; [rewrite Z.ltb_lt in Hlt; lia | rewrite Z.ltb_ge in Hlt].
  reflexivity.
Qed.

Lemma Zrange_aux_succ_end : forall low n,
  Zrange_aux low (S n) = Zrange_aux low n ++ [low + Z.of_nat n].
Proof.
  intros low n.
  pose proof (Zrange_aux_app n 1 low) as H.
  replace (n + 1)%nat with (S n) in H by lia.
  rewrite H. simpl. reflexivity.
Qed.

Lemma Zrange_succ_end : forall low high,
  0 <= high - low ->
  Zrange low (high + 1) = Zrange low high ++ [high].
Proof.
  intros low high Hnonneg.
  unfold Zrange.
  replace (Z.to_nat (high + 1 - low)) with (S (Z.to_nat (high - low))) by lia.
  rewrite Zrange_aux_succ_end.
  replace (low + Z.of_nat (Z.to_nat (high - low))) with high by lia.
  reflexivity.
Qed.

Lemma RunAssignments_zero : forall n destinations operands initial,
  RunAssignments n destinations operands 0 initial = initial.
Proof.
  intros. unfold RunAssignments, Zrange.
  replace (Z.to_nat (0 - 0)) with 0%nat by lia.
  reflexivity.
Qed.

Lemma RunAssignments_step : forall n destinations operands step initial,
  0 <= step ->
  RunAssignments n destinations operands (step + 1) initial =
  replace_Znth (Znth step destinations 0)
    (OperandValue n (RunAssignments n destinations operands step initial)
      (Znth step operands 0)) (RunAssignments n destinations operands step initial).
Proof.
  intros n destinations operands step initial Hstep.
  unfold RunAssignments.
  rewrite Zrange_succ_end by lia.
  rewrite fold_left_app. simpl. reflexivity.
Qed.

Lemma ClassifiedUnknownCount_all_neg : forall n states,
  (forall index, 1 <= index <= n -> Znth index states (-1) = -1) ->
  ClassifiedUnknownCount n states = 0.
Proof.
  intros n states Hstates.
  unfold ClassifiedUnknownCount.
  destruct (filter (fun index => Znth index states (-1) =? 1)
                   (Zrange 1 (n + 1))) as [|index rest] eqn:Hfilter.
  - reflexivity.
  - exfalso.
    assert (HinResult : In index
      (filter (fun index => Znth index states (-1) =? 1) (Zrange 1 (n + 1)))).
    { rewrite Hfilter. left. reflexivity. }
    apply filter_In in HinResult.
    destruct HinResult as [HinRange Htest].
    apply In_Zrange in HinRange.
    assert (Hle : index <= n) by lia.
    specialize (Hstates index (conj (proj1 HinRange) Hle)).
    rewrite Hstates in Htest. discriminate.
Qed.
Lemma ClassifiedUnknownCount_all_neg_zero : forall n states,
  (forall index, 1 <= index <= n -> Znth index states 0 = -1) ->
  ClassifiedUnknownCount n states = 0.
Proof.
  intros n states Hstates.
  unfold ClassifiedUnknownCount.
  destruct (filter (fun index => Z.eqb (Znth index states (-1)) 1)
                   (Zrange 1 (n + 1))) as [|index rest] eqn:Hfilter.
  - reflexivity.
  - exfalso.
    assert (HinResult : In index
      (filter (fun index => Z.eqb (Znth index states (-1)) 1) (Zrange 1 (n + 1)))).
    { rewrite Hfilter. left. reflexivity. }
    apply filter_In in HinResult.
    destruct HinResult as [HinRange Htest].
    apply In_Zrange in HinRange.
    assert (Hgood : 1 <= index <= n) by lia.
    specialize (Hstates index Hgood).
    destruct (Z_lt_ge_dec index (Zlength states)) as [Hlt | Hge].
    + assert (Hnonneg : 0 <= index) by lia.
      rewrite (Znth_indep states index 0 (-1) (conj Hnonneg Hlt)) in Hstates.
      rewrite Hstates in Htest. discriminate.
    + unfold Znth in Hstates.
      assert (Hoverflow : nth (Z.to_nat index) states 0 = 0).
      { apply nth_overflow. rewrite Zlength_correct in Hge; lia. }
      rewrite Hoverflow in Hstates. lia.
Qed.
Lemma RunAssignments_Zlength_nat : forall k n destinations operands initial,
  Zlength (RunAssignments n destinations operands (Z.of_nat k) initial) = Zlength initial.
Proof.
  induction k as [|k IH]; intros n destinations operands initial.
  - replace (Z.of_nat 0) with 0 by lia.
    rewrite RunAssignments_zero. reflexivity.
  - replace (Z.of_nat (S k)) with (Z.of_nat k + 1) by lia.
    rewrite RunAssignments_step by lia.
    rewrite Zlength_replace_Znth. apply IH.
Qed.

Lemma RunAssignments_Zlength : forall n destinations operands through initial,
  0 <= through ->
  Zlength (RunAssignments n destinations operands through initial) = Zlength initial.
Proof.
  intros n destinations operands through initial Hthrough.
  pose proof (RunAssignments_Zlength_nat (Z.to_nat through) n destinations operands initial) as H.
  rewrite Z2Nat.id in H by lia. exact H.
Qed.

Lemma OperandValue_const_zero : forall n values,
  OperandValue n values 0 = 0.
Proof.
  intros n values. unfold OperandValue.
  destruct (0 =? 0) eqn:H0; [reflexivity | rewrite Z.eqb_neq in H0; lia].
Qed.

Lemma OperandValue_const_pos : forall n values,
  0 < n -> OperandValue n values (n + 1) = 1.
Proof.
  intros n values Hn. unfold OperandValue.
  destruct (n + 1 =? 0) eqn:H0; [rewrite Z.eqb_eq in H0; lia | rewrite Z.eqb_neq in H0].
  destruct (n + 1 =? n + 1) eqn:Hsame; [reflexivity | rewrite Z.eqb_neq in Hsame; lia].
Qed.

Lemma OperandValue_const_neg : forall n values,
  0 < n -> OperandValue n values (-(n + 1)) = -1.
Proof.
  intros n values Hn. unfold OperandValue.
  destruct (-(n + 1) =? 0) eqn:H0; [rewrite Z.eqb_eq in H0; lia | rewrite Z.eqb_neq in H0].
  destruct (-(n + 1) =? n + 1) eqn:Hp; [rewrite Z.eqb_eq in Hp; lia | rewrite Z.eqb_neq in Hp].
  destruct (-(n + 1) =? -(n + 1)) eqn:Hsame; [reflexivity | rewrite Z.eqb_neq in Hsame; lia].
Qed.

Lemma OperandValue_pos_var : forall n values token,
  0 < n -> 0 < token -> token <> n + 1 ->
  OperandValue n values token = Znth token values 0.
Proof.
  intros n values token Hn Hpos HnotConst.
  unfold OperandValue.
  destruct (token =? 0) eqn:H0; [rewrite Z.eqb_eq in H0; lia |].
  destruct (token =? n + 1) eqn:Hp; [rewrite Z.eqb_eq in Hp; contradiction |].
  destruct (token =? -(n + 1)) eqn:Hneg; [rewrite Z.eqb_eq in Hneg; lia |].
  destruct (token <? 0) eqn:Hlt; [rewrite Z.ltb_lt in Hlt; lia |].
  reflexivity.
Qed.

Lemma OperandValue_neg_var : forall n values token,
  0 < n -> token < 0 -> token <> -(n + 1) ->
  OperandValue n values token = - Znth (- token) values 0.
Proof.
  intros n values token Hn Hneg HnotConst.
  unfold OperandValue.
  destruct (token =? 0) eqn:H0; [rewrite Z.eqb_eq in H0; lia |].
  destruct (token =? n + 1) eqn:Hp; [rewrite Z.eqb_eq in Hp; lia |].
  destruct (token =? -(n + 1)) eqn:Hc; [rewrite Z.eqb_eq in Hc; contradiction |].
  destruct (token <? 0) eqn:Hlt; [reflexivity | rewrite Z.ltb_ge in Hlt; lia].
Qed.

Lemma OperandValue_neg_bounded : forall n values token,
  0 < n ->
  -(n + 1) <= token <= n + 1 ->
  OperandValue n values (- token) = - OperandValue n values token.
Proof.
  intros n values token Hn Hbounds.
  destruct (Z.eq_dec token 0) as [Hz | Hz].
  - subst token.
    rewrite OperandValue_const_zero, OperandValue_const_zero. ring.
  - destruct (Z.eq_dec token (n + 1)) as [Hp | Hp].
    + subst token.
      rewrite OperandValue_const_neg by lia.
      rewrite OperandValue_const_pos by lia.
      reflexivity.
    + destruct (Z.eq_dec token (-(n + 1))) as [Hc | Hc].
      * subst token.
        replace (- (-(n + 1))) with (n + 1) by ring.
        rewrite OperandValue_const_pos by lia.
        rewrite OperandValue_const_neg by lia.
        reflexivity.
      * destruct (Z_lt_ge_dec token 0) as [Hneg | Hnonneg].
        -- rewrite (OperandValue_pos_var n values (- token) Hn ltac:(lia)
              ltac:(intro Heq; apply Hp; lia)).
           rewrite (OperandValue_neg_var n values token Hn Hneg Hc).
           ring.
        -- assert (Hpos : 0 < token) by lia.
           rewrite (OperandValue_neg_var n values (- token) Hn ltac:(lia)
             ltac:(intro Heq; apply Hc; lia)).
           rewrite (OperandValue_pos_var n values token Hn Hpos Hp).
           replace (- - token) with token by ring. reflexivity.
Qed.

Lemma RepresentsAssignments_update :
 forall n step dest op expr newval,
  0 <= step ->
  1 <= Znth step dest 0 <= n ->
  Zlength expr = n+1 ->
  RepresentsAssignments n step dest op expr ->
  (forall initial, ThreeValued n initial ->
     OperandValue n initial newval =
     OperandValue n (RunAssignments n dest op step initial) (Znth step op 0)) ->
  RepresentsAssignments n (step+1) dest op (replace_Znth (Znth step dest 0) newval expr).
Proof.
  intros n step dest op expr newval Hstep Hdest Hlen Hrep Heval.
  intros initial Hinit index Hindex.
  set (current := RunAssignments n dest op step initial).
  assert (Hdestlen : 0 <= Znth step dest 0 < Zlength expr) by lia.
  assert (Hcurrentdestlen : 0 <= Znth step dest 0 < Zlength current) by
    (unfold current; rewrite RunAssignments_Zlength by lia; rewrite (proj1 Hinit); lia).
  assert (Hindexlen : 0 <= index < Zlength expr) by lia.
  assert (Hcurrentindexlen : 0 <= index < Zlength current) by
    (unfold current; rewrite RunAssignments_Zlength by lia; rewrite (proj1 Hinit); lia).
  rewrite RunAssignments_step by lia.
  fold current.
  destruct (Z.eq_dec index (Znth step dest 0)) as [Hsame | Hdiff].
  - subst index.
    rewrite (Znth_replace_Znth_Same 0 expr (Znth step dest 0) newval Hdestlen).
    rewrite (Znth_replace_Znth_Same 0 current
      (Znth step dest 0)
      (OperandValue n current (Znth step op 0)) Hcurrentdestlen).
    exact (Heval initial Hinit).
  - rewrite (Znth_replace_Znth_Diff 0 expr (Znth step dest 0) index newval
      Hdestlen Hindexlen ltac:(intro Heq; apply Hdiff; lia)).
    rewrite (Znth_replace_Znth_Diff 0 current
      (Znth step dest 0) index
      (OperandValue n current (Znth step op 0))
      Hcurrentdestlen Hcurrentindexlen ltac:(intro Heq; apply Hdiff; lia)).
    exact (Hrep initial Hinit index Hindex).
Qed.
Lemma length_Zrange_aux : forall low count,
  length (Zrange_aux low count) = count.
Proof.
  intros low count. revert low. induction count as [|count IH]; intro low; simpl.
  - reflexivity.
  - rewrite IH with (low := low + 1). reflexivity.
Qed.

Lemma length_Zrange : forall low high,
  length (Zrange low high) = Z.to_nat (high - low).
Proof.
  intros low high. unfold Zrange. apply length_Zrange_aux.
Qed.

Lemma Zlength_Zrange : forall low high,
  0 <= high - low -> Zlength (Zrange low high) = high - low.
Proof.
  intros low high Hnonneg.
  rewrite Zlength_correct, length_Zrange.
  apply Z2Nat.id; exact Hnonneg.
Qed.

Lemma In_firstn_index_nat : forall count (values : list Z) element,
  In element (firstn count values) ->
  exists (position : nat), (position < count)%nat /\ (position < length values)%nat /\
    nth position values 0 = element.
Proof.
  induction count as [|count IH]; intros values element Hin; simpl in Hin.
  - contradiction.
  - destruct values as [|head tail].
    + contradiction.
    + simpl in Hin. destruct Hin as [Heq | HinTail].
      * subst element. exists O. simpl. repeat split; lia.
      * destruct (IH tail element HinTail) as [position [Hcount [Hlength Hnth]]].
        exists (S position). simpl. repeat split; lia.
Qed.

Lemma In_sublist0_index : forall (values : list Z) depth element,
  0 <= depth ->
  In element (sublist 0 depth values) ->
  exists index, 0 <= index < depth /\ Znth index values 0 = element.
Proof.
  intros values depth element Hdepth Hin.
  unfold sublist in Hin. simpl in Hin.
  destruct (In_firstn_index_nat (Z.to_nat depth) values element Hin)
    as [position [Hposition [Hlength Hnth]]].
  exists (Z.of_nat position).
  assert (Hzpos : Z.of_nat position < depth).
  { assert (Hz : Z.of_nat position < Z.of_nat (Z.to_nat depth)) by
      (apply Nat2Z.inj_lt; exact Hposition).
    rewrite Z2Nat.id in Hz by lia. exact Hz. }
  split; [split; lia |].
  unfold Znth. rewrite Nat2Z.id. exact Hnth.
Qed.

Lemma prefix_nodup_bound_closed : forall (values : list Z) depth low high,
  0 <= depth -> depth <= Zlength values -> low <= high ->
  NoDup (sublist 0 depth values) ->
  (forall index, 0 <= index < depth -> low <= Znth index values 0 <= high) ->
  depth <= high - low + 1.
Proof.
  intros values depth low high Hdepth HleLength HlowHigh Hnodup Hbound.
  assert (Hincl : incl (sublist 0 depth values) (Zrange low (high + 1))).
  { intros element Hin.
    destruct (In_sublist0_index values depth element Hdepth Hin)
      as [index [Hindex Helement]].
    apply In_Zrange.
    specialize (Hbound index Hindex).
    rewrite Helement in Hbound. lia. }
  pose proof (NoDup_incl_length Hnodup Hincl) as Hlength.
  assert (Hzlength : Z.of_nat (length (sublist 0 depth values)) <=
                     Z.of_nat (length (Zrange low (high + 1)))) by
    (apply Nat2Z.inj_le; exact Hlength).
  assert (Hzprefix : Zlength (sublist 0 depth values) = depth) by
    (apply Zlength_sublist0; split; assumption).
  assert (Hzrange : Zlength (Zrange low (high + 1)) = high + 1 - low) by
    (apply Zlength_Zrange; lia).
  assert (HzprefixNat : Z.of_nat (length (sublist 0 depth values)) = depth) by
    (rewrite <- Zlength_correct; exact Hzprefix).
  assert (HzrangeNat : Z.of_nat (length (Zrange low (high + 1))) = high + 1 - low) by
    (rewrite <- Zlength_correct; exact Hzrange).
  rewrite HzprefixNat, HzrangeNat in Hzlength. lia.
Qed.

Lemma NegationsAlong_bounds : forall expressions path depth,
  0 <= NegationsAlong expressions path depth <= 1.
Proof.
  intros expressions path depth. unfold NegationsAlong.
  pose proof (Z.mod_pos_bound (Zlength (filter (fun index =>
      Znth (Znth index path 0) expressions 0 <? 0) (Zrange 0 depth))) 2 ltac:(lia)) as Hmod.
  lia.
Qed.

Lemma CurrentDependencyWalk_depth_le_Zlength : forall n start vertex depth parity
    expressions states path,
  0 <= depth ->
  CurrentDependencyWalk n start vertex depth parity expressions states path ->
  depth <= Zlength path.
Proof.
  intros n start vertex depth parity expressions states path Hdepth Hwalk.
  destruct Hwalk as [_ [_ [_ [_ [Hslots _]]]]].
  destruct (Z_le_gt_dec depth (Zlength path)) as [Hle | Hgt].
  - exact Hle.
  - exfalso.
    assert (Hlt : Zlength path < depth) by lia.
    pose proof (Zlength_nonneg path) as Hnonneg.
    specialize (Hslots (Zlength path) (conj Hnonneg Hlt)).
    unfold Znth in Hslots.
    assert (Hoverflow : nth (Z.to_nat (Zlength path)) path 0 = 0).
    { apply nth_overflow. rewrite Zlength_correct, Nat2Z.id. lia. }
    destruct Hslots as [Hrange _]. rewrite Hoverflow in Hrange. lia.
Qed.

Lemma CurrentDependencyWalk_depth_le_n : forall n start vertex depth parity
    expressions states path,
  1 <= n -> 0 <= depth ->
  CurrentDependencyWalk n start vertex depth parity expressions states path ->
  depth <= n.
Proof.
  intros n start vertex depth parity expressions states path Hn Hdepth Hwalk.
  assert (HleLength := CurrentDependencyWalk_depth_le_Zlength n start vertex depth parity
    expressions states path Hdepth Hwalk).
  destruct Hwalk as [_ [_ [Hnodup [_ [Hslots _]]]]].
  pose proof (prefix_nodup_bound_closed path depth 1 n Hdepth HleLength (ltac:(lia)) Hnodup
    (ltac:(intros index Hindex; specialize (Hslots index Hindex);
           destruct Hslots as [Hrange _]; exact Hrange))) as Hbound.
  lia.
Qed.

Lemma CurrentDependencyWalk_depth_lt : forall n start vertex depth parity
    expressions states path,
  1 <= n -> 0 <= depth -> 1 <= vertex <= n ->
  CurrentDependencyWalk n start vertex depth parity expressions states path ->
  Znth vertex states 0 = -1 ->
  depth < n.
Proof.
  intros n start vertex depth parity expressions states path Hn Hdepth HvertexRange Hwalk Hunvisited.
  assert (HleN := CurrentDependencyWalk_depth_le_n n start vertex depth parity
    expressions states path Hn Hdepth Hwalk).
  assert (HleLength := CurrentDependencyWalk_depth_le_Zlength n start vertex depth parity
    expressions states path Hdepth Hwalk).
  destruct Hwalk as [_ [_ [Hnodup [_ [Hslots _]]]]].
  destruct (Z.eq_dec depth n) as [HeqDepth | HneDepth].
  - exfalso.
    assert (HprefixDepth : Zlength (sublist 0 depth path) = depth) by
      (apply Zlength_sublist0; split; lia).
    assert (HprefixZ : Zlength (sublist 0 depth path) = n) by lia.
    pose proof (Zlength_Zrange 1 (n + 1) (ltac:(lia))) as HrangeCalc.
    assert (HrangeZ : Zlength (Zrange 1 (n + 1)) = n) by lia.
    assert (Hincl : incl (sublist 0 depth path) (Zrange 1 (n + 1))).
    { intros element Hin.
      destruct (In_sublist0_index path depth element Hdepth Hin)
        as [index [Hindex Helement]].
      apply In_Zrange. specialize (Hslots index Hindex).
      destruct Hslots as [Hrange _]. rewrite Helement in Hrange. lia. }
    destruct (in_dec Z.eq_dec vertex (sublist 0 depth path)) as [HvertexIn | HnotIn].
    + destruct (In_sublist0_index path depth vertex Hdepth HvertexIn)
        as [index [Hindex Hpath]].
      specialize (Hslots index Hindex). destruct Hslots as [_ [Hstate _]].
      rewrite Hpath in Hstate.
      pose proof (NegationsAlong_bounds expressions path index) as HparityBound.
      destruct (Z_lt_ge_dec vertex (Zlength states)) as [HvertexLen | HvertexOut].
      * assert (HvertexNonneg : 0 <= vertex) by lia.
        rewrite (Znth_indep states vertex 0 (-1) (conj HvertexNonneg HvertexLen)) in Hunvisited.
        rewrite Hunvisited in Hstate. lia.
      * unfold Znth in Hunvisited.
        assert (Hoverflow : nth (Z.to_nat vertex) states 0 = 0).
        { apply nth_overflow. rewrite Zlength_correct in HvertexOut; lia. }
        rewrite Hoverflow in Hunvisited. lia.
    + exfalso.
      assert (HconsNoDup : NoDup (vertex :: sublist 0 depth path)) by
        (constructor; assumption).
      assert (HconsIncl : incl (vertex :: sublist 0 depth path) (Zrange 1 (n + 1))).
      { intros element Hin. destruct Hin as [Helement | HinTail].
        - subst element. apply In_Zrange. lia.
        - apply Hincl; exact HinTail. }
      pose proof (NoDup_incl_length HconsNoDup HconsIncl) as HlenConsNat.
      assert (HzlenCons : Z.of_nat (length (vertex :: sublist 0 depth path)) <=
                          Z.of_nat (length (Zrange 1 (n + 1)))) by
        (apply Nat2Z.inj_le; exact HlenConsNat).
      assert (HzprefixNat : Z.of_nat (length (sublist 0 depth path)) = n) by
        (rewrite <- Zlength_correct; exact HprefixZ).
      assert (HzrangeNat : Z.of_nat (length (Zrange 1 (n + 1))) = n) by
        (rewrite <- Zlength_correct; exact HrangeZ).
      assert (Hzcons : Z.of_nat (length (vertex :: sublist 0 depth path)) =
                       1 + Z.of_nat (length (sublist 0 depth path))).
      { change (Z.of_nat (S (length (sublist 0 depth path))) =
                1 + Z.of_nat (length (sublist 0 depth path))).
        rewrite Nat2Z.inj_succ. lia. }
      rewrite Hzcons, HzprefixNat, HzrangeNat in HzlenCons. lia.
  - lia.
Qed.

Lemma Zlength_filter_ext_in : forall {A : Type} (values : list A)
    (test1 test2 : A -> bool),
  (forall element, In element values -> test1 element = test2 element) ->
  Zlength (filter test1 values) = Zlength (filter test2 values).
Proof.
  induction values as [|head tail IH]; intros test1 test2 Hext; simpl.
  - reflexivity.
  - assert (Hhead : test1 head = test2 head) by (apply Hext; left; reflexivity).
    rewrite Hhead.
    destruct (test2 head) eqn:Htest.
    + simpl. rewrite !Zlength_cons. f_equal.
      apply IH. intros element Hin. apply Hext. right. exact Hin.
    + simpl. apply IH. intros element Hin. apply Hext. right. exact Hin.
Qed.

Lemma ClassifiedUnknownCount_replace_unvisited : forall n states vertex newval,
  0 <= vertex <= n ->
  Znth vertex states 0 = -1 ->
  newval <> 1 ->
  ClassifiedUnknownCount n (replace_Znth vertex newval states) =
  ClassifiedUnknownCount n states.
Proof.
  intros n states vertex newval HvertexRange Hunvisited HnewNot.
  unfold ClassifiedUnknownCount.
  apply Zlength_filter_ext_in.
  intros index HinRangeRaw.
  apply In_Zrange in HinRangeRaw.
  assert (HindexRange : 1 <= index <= n) by lia.
  destruct (Z_lt_ge_dec vertex (Zlength states)) as [HvertexLen | HvertexOut].
  - assert (HvertexInRange : 0 <= vertex < Zlength states) by lia.
    assert (HunvisitedDefault : Znth vertex states (-1) = -1).
    { rewrite <- (Znth_indep states vertex 0 (-1) HvertexInRange). exact Hunvisited. }
    destruct (Z.eq_dec index vertex) as [Hsame | Hdiff].
    + subst index.
      rewrite (Znth_replace_Znth_Same (-1) states vertex newval HvertexInRange).
      rewrite HunvisitedDefault. simpl.
      destruct (newval =? 1) eqn:Htest.
      * apply Z.eqb_eq in Htest. contradiction.
      * reflexivity.
    + destruct (Z_lt_ge_dec index (Zlength states)) as [HindexLen | HindexOut].
      * assert (HindexInRange : 0 <= index < Zlength states) by lia.
        assert (Hneq : vertex <> index) by lia.
        rewrite (Znth_replace_Znth_Diff (-1) states vertex index newval
          HvertexInRange HindexInRange Hneq).
        reflexivity.
      * assert (HlenUpdated : Zlength (replace_Znth vertex newval states) =
                              Zlength states).
        { rewrite Zlength_replace_Znth. reflexivity. }
        assert (HindexOutUpdated : index >= Zlength (replace_Znth vertex newval states))
          by (rewrite HlenUpdated; lia).
        unfold Znth.
        assert (HoverflowOld : nth (Z.to_nat index) states (-1) = -1).
        { apply nth_overflow. rewrite Zlength_correct in HindexOut; lia. }
        assert (HoverflowNew : nth (Z.to_nat index) (replace_Znth vertex newval states) (-1) = -1).
        { apply nth_overflow. rewrite Zlength_correct in HindexOutUpdated; lia. }
        rewrite HoverflowNew, HoverflowOld. reflexivity.
  - exfalso.
    unfold Znth in Hunvisited.
    assert (Hoverflow : nth (Z.to_nat vertex) states 0 = 0).
    { apply nth_overflow. rewrite Zlength_correct in HvertexOut; lia. }
    rewrite Hoverflow in Hunvisited. lia.
Qed.

Lemma NoDup_append_single : forall (values : list Z) element,
  NoDup values -> ~ In element values -> NoDup (values ++ [element]).
Proof.
  induction values as [|head tail IH]; intros element Hnodup HnotIn; simpl.
  - constructor.
    + intro Hin; contradiction.
    + constructor.
  - inversion Hnodup as [|head' tail' HheadNot HtailNoDup]; subst.
    constructor.
    + intro Hin. apply in_app_or in Hin.
      destruct Hin as [HinTail | HinSingle].
      * exact (HheadNot HinTail).
      * destruct HinSingle as [Heq | Hfalse].
        -- subst element. apply HnotIn. left. reflexivity.
        -- contradiction.
    + apply IH.
      * exact HtailNoDup.
      * intro HinTail. apply HnotIn. right. exact HinTail.
Qed.

Lemma sublist_replace_at_boundary : forall (path : list Z) depth vertex,
  0 <= depth ->
  depth < Zlength path ->
  sublist 0 (depth + 1) (replace_Znth depth vertex path) =
  sublist 0 depth path ++ [vertex].
Proof.
  intros path depth vertex Hdepth HlengthPath.
  set (updated := replace_Znth depth vertex path).
  assert (HreplaceRange : 0 <= depth < Zlength path) by lia.
  assert (HlenUpdated : Zlength updated = Zlength path).
  { unfold updated. rewrite Zlength_replace_Znth. reflexivity. }
  assert (Hprefix : sublist 0 depth updated = sublist 0 depth path).
  { unfold updated. rewrite (replace_Znth_decomp depth path vertex HreplaceRange).
    set (prefix := firstn (Z.to_nat depth) path).
    set (suffix := vertex :: skipn (S (Z.to_nat depth)) path).
    change (sublist 0 depth (prefix ++ suffix) = sublist 0 depth path).
    assert (HprefixIsSublist : prefix = sublist 0 depth path).
    { unfold prefix, sublist. simpl. reflexivity. }
    assert (HlenPrefix : Zlength prefix = depth).
    { rewrite HprefixIsSublist. apply Zlength_sublist0. split; lia. }
    assert (HsplitReq1 : 0 <= 0 <= depth) by lia.
    assert (HsplitReq2 : depth <= Zlength prefix) by lia.
    rewrite (sublist_split_app_l 0 depth prefix suffix HsplitReq1 HsplitReq2).
    assert (HsublistPrefix : sublist 0 depth prefix = prefix).
    { apply sublist_self. exact (eq_sym HlenPrefix). }
    rewrite HsublistPrefix, HprefixIsSublist. reflexivity.
  }
  assert (Hsingle : sublist depth (depth + 1) updated = [vertex]).
  { assert (HsingleRange : 0 <= depth < Zlength updated) by lia.
    pose proof (@sublist_single Z 0 depth updated HsingleRange) as Htmp.
    rewrite Htmp. unfold updated.
    rewrite (Znth_replace_Znth_Same 0 path depth vertex HreplaceRange).
    reflexivity.
  }
  assert (Hsplit1 : 0 <= 0 <= depth) by lia.
  assert (Hsplit2 : depth <= depth + 1 <= Zlength updated) by lia.
  rewrite (sublist_split 0 (depth + 1) depth updated Hsplit1 Hsplit2).
  rewrite Hprefix, Hsingle. reflexivity.
Qed.

Lemma NegationsAlong_extend : forall expressions path depth vertex,
  0 <= depth ->
  depth < Zlength path ->
  NegationsAlong expressions (replace_Znth depth vertex path) (depth + 1) =
  (NegationsAlong expressions path depth +
    (if Znth vertex expressions 0 <? 0 then 1 else 0)) mod 2.
Proof.
  intros expressions path depth vertex Hdepth HlengthPath.
  set (updated := replace_Znth depth vertex path).
  assert (HreplaceRange : 0 <= depth < Zlength path) by lia.
  assert (HnewAtDepth : Znth depth updated 0 = vertex).
  { unfold updated. apply Znth_replace_Znth_Same. exact HreplaceRange. }
  unfold NegationsAlong.
  assert (HprefixFilter :
    Zlength (filter (fun index => Znth (Znth index updated 0) expressions 0 <? 0)
                    (Zrange 0 depth)) =
    Zlength (filter (fun index => Znth (Znth index path 0) expressions 0 <? 0)
                    (Zrange 0 depth))).
  { apply Zlength_filter_ext_in. intros index HinRangeRaw.
    apply In_Zrange in HinRangeRaw.
    assert (HindexRange : 0 <= index < Zlength path) by lia.
    assert (Hneq : depth <> index) by lia.
    unfold updated.
    rewrite (Znth_replace_Znth_Diff 0 path depth index vertex
      HreplaceRange HindexRange Hneq).
    reflexivity.
  }
  assert (HrangeReq : 0 <= depth - 0) by lia.
  rewrite (Zrange_succ_end 0 depth HrangeReq).
  rewrite filter_app, Zlength_app.
  rewrite HprefixFilter.
  simpl.
  rewrite HnewAtDepth.
  destruct (Znth vertex expressions 0 <? 0) eqn:Htest.
  - rewrite Zlength_cons. simpl.
    rewrite Zplus_mod. simpl. reflexivity.
  - simpl. rewrite !Z.add_0_r. rewrite Z.mod_mod by lia. reflexivity.
Qed.

Lemma NegationsAlong_replace_tail_unchanged : forall expressions path depth vertex bound,
  0 <= depth ->
  depth < Zlength path ->
  0 <= bound ->
  bound <= depth ->
  NegationsAlong expressions (replace_Znth depth vertex path) bound =
  NegationsAlong expressions path bound.
Proof.
  intros expressions path depth vertex bound Hdepth HlengthPath Hbound HboundLe.
  unfold NegationsAlong.
  assert (HreplaceRange : 0 <= depth < Zlength path) by lia.
  assert (HfilterLength :
    Zlength (filter (fun index => Znth (Znth index (replace_Znth depth vertex path) 0) expressions 0 <? 0)
                    (Zrange 0 bound)) =
    Zlength (filter (fun index => Znth (Znth index path 0) expressions 0 <? 0)
                    (Zrange 0 bound))).
  { apply Zlength_filter_ext_in. intros index HinRangeRaw.
    apply In_Zrange in HinRangeRaw.
    assert (HindexRangePath : 0 <= index < Zlength path) by lia.
    assert (Hneq : depth <> index) by lia.
    rewrite (Znth_replace_Znth_Diff 0 path depth index vertex
      HreplaceRange HindexRangePath Hneq).
    reflexivity. }
  rewrite HfilterLength. reflexivity.
Qed.

Lemma CurrentDependencyWalk_current_not_in_prefix : forall n start vertex depth parity
    expressions states path,
  0 <= depth ->
  1 <= vertex <= n ->
  CurrentDependencyWalk n start vertex depth parity expressions states path ->
  Znth vertex states 0 = -1 ->
  ~ In vertex (sublist 0 depth path).
Proof.
  intros n start vertex depth parity expressions states path
    Hdepth HvertexRange Hwalk Hunvisited HinPrefix.
  destruct (In_sublist0_index path depth vertex Hdepth HinPrefix)
    as [index [Hindex Hpath]].
  destruct Hwalk as [_ [_ [_ [_ [Hslots _]]]]].
  specialize (Hslots index Hindex).
  destruct Hslots as [_ [Hstate _]].
  rewrite Hpath in Hstate.
  pose proof (NegationsAlong_bounds expressions path index) as HparityBound.
  destruct (Z_lt_ge_dec vertex (Zlength states)) as [HvertexLen | HvertexOut].
  - assert (HvertexNonneg : 0 <= vertex) by lia.
    rewrite (Znth_indep states vertex 0 (-1) (conj HvertexNonneg HvertexLen))
      in Hunvisited.
    rewrite Hunvisited in Hstate. lia.
  - unfold Znth in Hunvisited.
    assert (Hoverflow : nth (Z.to_nat vertex) states 0 = 0).
    { apply nth_overflow. rewrite Zlength_correct in HvertexOut; lia. }
    rewrite Hoverflow in Hunvisited. lia.
Qed.

Lemma CurrentDependencyWalk_extend : forall n start vertex next depth parity parity'
    expressions states path,
  1 <= n ->
  0 <= depth ->
  depth < Zlength path ->
  Zlength states = n + 1 ->
  1 <= vertex <= n ->
  CurrentDependencyWalk n start vertex depth parity expressions states path ->
  Znth vertex states 0 = -1 ->
  0 <= parity <= 1 ->
  parity' = (parity + (if Znth vertex expressions 0 <? 0 then 1 else 0)) mod 2 ->
  Z.abs (Znth vertex expressions 0) = next ->
  CurrentDependencyWalk n start next (depth + 1) parity' expressions
    (replace_Znth vertex (-2 - parity) states)
    (replace_Znth depth vertex path).
Proof.
  intros n start vertex next depth parity parity' expressions states path
    Hn Hdepth HlengthPath HlengthStates HvertexRange Hwalk Hunvisited
    HparityRange HparityUpdate HnextAbs.
  set (updatedPath := replace_Znth depth vertex path).
  set (updatedStates := replace_Znth vertex (-2 - parity) states).
  assert (HreplacePathRange : 0 <= depth < Zlength path) by lia.
  assert (HlenPathUpdated : Zlength updatedPath = Zlength path).
  { unfold updatedPath. rewrite Zlength_replace_Znth. reflexivity. }
  assert (HvertexInStates : 0 <= vertex < Zlength states).
  { rewrite HlengthStates. lia. }
  assert (HunvisitedDefault : Znth vertex states (-1) = -1).
  { rewrite <- (Znth_indep states vertex 0 (-1) HvertexInStates). exact Hunvisited. }
  assert (HnotIn := CurrentDependencyWalk_current_not_in_prefix n start vertex depth parity
    expressions states path Hdepth HvertexRange Hwalk Hunvisited).
  assert (HprefixEq : sublist 0 (depth + 1) updatedPath =
                      sublist 0 depth path ++ [vertex]).
  { unfold updatedPath.
    apply sublist_replace_at_boundary; assumption. }
  assert (HnewAtDepth : Znth depth updatedPath 0 = vertex).
  { unfold updatedPath. apply Znth_replace_Znth_Same. exact HreplacePathRange. }
  assert (HstateAtVertex : Znth vertex updatedStates (-1) = -2 - parity).
  { unfold updatedStates. apply Znth_replace_Znth_Same. exact HvertexInStates. }
  assert (HnegExt : NegationsAlong expressions updatedPath (depth + 1) =
      (NegationsAlong expressions path depth +
        (if Znth vertex expressions 0 <? 0 then 1 else 0)) mod 2).
  { unfold updatedPath. apply NegationsAlong_extend; assumption. }
  destruct Hwalk as [HwalkZero [HwalkPositive [HwalkNoDup
    [HparityOld [HwalkSlots HwalkExtra]]]]].
  unfold CurrentDependencyWalk.
  split.
  - intro Hbad. lia.
  - split.
    + intro HpositiveNew.
      destruct (Z.eq_dec depth 0) as [HdepthZero | HdepthNonzero].
      * assert (Hstart : vertex = start) by (apply HwalkZero; exact HdepthZero).
        assert (HzeroRange : 0 <= 0 < Zlength path) by lia.
        assert (Hsame : Znth 0 updatedPath 0 = vertex).
        { unfold updatedPath. rewrite HdepthZero.
          apply Znth_replace_Znth_Same. exact HzeroRange. }
        rewrite Hsame. exact Hstart.
      * assert (HdepthPositive : 0 < depth) by lia.
        assert (HzeroRange : 0 <= 0 < Zlength path) by lia.
        assert (Hneq : depth <> 0) by lia.
        assert (Hsame : Znth 0 updatedPath 0 = Znth 0 path 0).
        { unfold updatedPath.
          rewrite (Znth_replace_Znth_Diff 0 path depth 0 vertex
            HreplacePathRange HzeroRange Hneq). reflexivity. }
        rewrite Hsame. exact (HwalkPositive HdepthPositive).
    + split.
      * rewrite HprefixEq.
        apply NoDup_append_single.
        -- exact HwalkNoDup.
        -- exact HnotIn.
      * split.
        -- rewrite HnegExt. rewrite <- HparityOld. exact HparityUpdate.
        -- split.
           ++ intros index HindexNew.
              assert (Hcases : index < depth \/ index = depth) by lia.
              destruct Hcases as [HindexOld | HindexAtEnd].
              ** assert (HindexPathRange : 0 <= index < Zlength path) by lia.
                 assert (HpathNeq : depth <> index) by lia.
                 assert (HpathSame : Znth index updatedPath 0 = Znth index path 0).
                 { unfold updatedPath.
                   rewrite (Znth_replace_Znth_Diff 0 path depth index vertex
                     HreplacePathRange HindexPathRange HpathNeq). reflexivity. }
                 assert (HindexOldRange : 0 <= index < depth) by lia.
                 specialize (HwalkSlots index HindexOldRange).
                 destruct HwalkSlots as [HnodeRange [HnodeState HnodeAbs]].
                 rewrite HpathSame.
                 assert (HnodeInStates : 0 <= Znth index path 0 < Zlength states).
                 { rewrite HlengthStates. lia. }
                 assert (HnodeNeVertex : Znth index path 0 <> vertex).
                 { intro HnodeEq. rewrite HnodeEq in HnodeState.
                   rewrite HunvisitedDefault in HnodeState.
                   pose proof (NegationsAlong_bounds expressions path index) as HparityBound.
                   lia. }
                 assert (HvertexNeNode : vertex <> Znth index path 0) by lia.
                 assert (HstateSame : Znth (Znth index path 0) updatedStates (-1) =
                                      Znth (Znth index path 0) states (-1)).
                 { unfold updatedStates.
                   rewrite (Znth_replace_Znth_Diff (-1) states vertex
                     (Znth index path 0) (-2 - parity) HvertexInStates
                     HnodeInStates HvertexNeNode). reflexivity. }
                 assert (HnegSameIndex : NegationsAlong expressions updatedPath index =
                                         NegationsAlong expressions path index).
                 { unfold updatedPath.
                   apply NegationsAlong_replace_tail_unchanged
                     with (bound := index); lia. }
                 split.
                 --- exact HnodeRange.
                 --- split.
                     +++ rewrite HstateSame, HnegSameIndex. exact HnodeState.
                     +++ rewrite HnodeAbs.
                         destruct (index + 1 <? depth) eqn:HifOld;
                         destruct (index + 1 <? depth + 1) eqn:HifNew.
                         *** assert (HnextRangePath : 0 <= index + 1 < Zlength path) by
                               (apply Z.ltb_lt in HifOld; lia).
                             assert (HnextNeq : depth <> index + 1) by
                               (apply Z.ltb_lt in HifOld; lia).
                             assert (HnextSame : Znth (index + 1) updatedPath 0 =
                                                 Znth (index + 1) path 0).
                             { unfold updatedPath.
                               rewrite (Znth_replace_Znth_Diff 0 path depth (index + 1) vertex
                                 HreplacePathRange HnextRangePath HnextNeq). reflexivity. }
                             rewrite HnextSame. reflexivity.
                         *** apply Z.ltb_lt in HifOld. apply Z.ltb_ge in HifNew. lia.
                         *** apply Z.ltb_ge in HifOld.
                             assert (HnextEq : index + 1 = depth) by lia.
                             rewrite HnextEq, HnewAtDepth. reflexivity.
                         *** apply Z.ltb_ge in HifOld. apply Z.ltb_ge in HifNew. lia.
              ** subst index.
                 rewrite HnewAtDepth.
                 assert (HnegSameDepth : NegationsAlong expressions updatedPath depth =
                                         NegationsAlong expressions path depth).
                 { unfold updatedPath.
                   apply NegationsAlong_replace_tail_unchanged with (bound := depth); lia. }
                 split.
                 --- exact HvertexRange.
                 --- split.
                     +++ rewrite HstateAtVertex, HnegSameDepth, <- HparityOld. reflexivity.
                     +++ rewrite HnextAbs.
                         destruct (depth + 1 <? depth + 1) eqn:HbadTest.
                         *** apply Z.ltb_lt in HbadTest. lia.
                         *** reflexivity.
           ++ intros node HnodeRange Htag.
              destruct (Z.eq_dec node vertex) as [HnodeEq | HnodeNe].
              ** subst node. rewrite HprefixEq. apply in_or_app. right. left. reflexivity.
              ** assert (HnodeInStates : 0 <= node < Zlength states).
                 { rewrite HlengthStates. lia. }
                 assert (HvertexNeNode : vertex <> node) by lia.
                 assert (HstateSame : Znth node updatedStates (-1) = Znth node states (-1)).
                 { unfold updatedStates.
                   rewrite (Znth_replace_Znth_Diff (-1) states vertex node
                     (-2 - parity) HvertexInStates HnodeInStates HvertexNeNode).
                   reflexivity. }
                 rewrite HstateSame in Htag.
                 specialize (HwalkExtra node HnodeRange Htag).
                 rewrite HprefixEq. apply in_or_app. left. exact HwalkExtra.
Qed.

Lemma CurrentDependencyWalk_extend_neg : forall n start vertex depth parity
    expressions states path,
  1 <= n ->
  0 <= depth ->
  depth < Zlength path ->
  Zlength states = n + 1 ->
  1 <= vertex <= n ->
  CurrentDependencyWalk n start vertex depth parity expressions states path ->
  Znth vertex states 0 = -1 ->
  0 <= parity <= 1 ->
  Znth vertex expressions 0 < 0 ->
  CurrentDependencyWalk n start (-(Znth vertex expressions 0)) (depth + 1)
    (1 - parity) expressions
    (replace_Znth vertex (-2 - parity) states)
    (replace_Znth depth vertex path).
Proof.
  intros n start vertex depth parity expressions states path
    Hn Hdepth HlengthPath HlengthStates HvertexRange Hwalk Hunvisited
    HparityRange HexpressionNegative.
  apply CurrentDependencyWalk_extend
    with (next := -(Znth vertex expressions 0)) (parity' := 1 - parity);
    try assumption.
  - destruct (Znth vertex expressions 0 <? 0) eqn:Htest.
    + assert (HparityCases : parity = 0 \/ parity = 1) by lia.
      destruct HparityCases as [HparityZero | HparityOne]; subst; simpl; reflexivity.
    + apply Z.ltb_ge in Htest. lia.
  - rewrite Z.abs_neq by lia. reflexivity.
Qed.

Lemma CurrentDependencyWalk_extend_pos : forall n start vertex depth parity
    expressions states path,
  1 <= n ->
  0 <= depth ->
  depth < Zlength path ->
  Zlength states = n + 1 ->
  1 <= vertex <= n ->
  CurrentDependencyWalk n start vertex depth parity expressions states path ->
  Znth vertex states 0 = -1 ->
  0 <= parity <= 1 ->
  0 <= Znth vertex expressions 0 ->
  CurrentDependencyWalk n start (Znth vertex expressions 0) (depth + 1)
    parity expressions
    (replace_Znth vertex (-2 - parity) states)
    (replace_Znth depth vertex path).
Proof.
  intros n start vertex depth parity expressions states path
    Hn Hdepth HlengthPath HlengthStates HvertexRange Hwalk Hunvisited
    HparityRange HexpressionNonnegative.
  apply CurrentDependencyWalk_extend
    with (next := Znth vertex expressions 0) (parity' := parity);
    try assumption.
  - destruct (Znth vertex expressions 0 <? 0) eqn:Htest.
    + apply Z.ltb_lt in Htest. lia.
    + simpl. rewrite Z.add_0_r. symmetry. apply Z.mod_small. lia.
  - rewrite Z.abs_eq by exact HexpressionNonnegative. reflexivity.
Qed.

Lemma ClassifiedVariables_replace_unvisited : forall n expressions states vertex newval,
  0 <= vertex <= n ->
  Znth vertex states 0 = -1 ->
  newval < 0 ->
  ClassifiedVariables n expressions states ->
  ClassifiedVariables n expressions (replace_Znth vertex newval states).
Proof.
  intros n expressions states vertex newval HvertexRange Hunvisited HnewNegative Hclassified.
  assert (HvertexInStates : 0 <= vertex < Zlength states).
  { destruct (Z_lt_ge_dec vertex (Zlength states)) as [Hlen | Hout].
    - lia.
    - exfalso. unfold Znth in Hunvisited.
      assert (Hoverflow : nth (Z.to_nat vertex) states 0 = 0).
      { apply nth_overflow. rewrite Zlength_correct in Hout; lia. }
      rewrite Hoverflow in Hunvisited. lia. }
  assert (HlenUpdated : Zlength (replace_Znth vertex newval states) = Zlength states).
  { rewrite Zlength_replace_Znth. reflexivity. }
  unfold ClassifiedVariables. intros index HindexRange HnonnegUpdated.
  destruct (Z.eq_dec vertex index) as [Hsame | Hdifferent].
  - subst index.
    rewrite (Znth_replace_Znth_Same (-1) states vertex newval HvertexInStates)
      in HnonnegUpdated.
    exfalso. lia.
  - destruct (Z_lt_ge_dec index (Zlength states)) as [HindexLen | HindexOut].
    + assert (HindexInStates : 0 <= index < Zlength states) by lia.
      assert (HvertexNeIndex : vertex <> index) by lia.
      rewrite (Znth_replace_Znth_Diff (-1) states vertex index newval
        HvertexInStates HindexInStates HvertexNeIndex) in HnonnegUpdated.
      rewrite (Znth_replace_Znth_Diff (-1) states vertex index newval
        HvertexInStates HindexInStates HvertexNeIndex).
      exact (Hclassified index HindexRange HnonnegUpdated).
    + assert (HindexOutUpdated :
        index >= Zlength (replace_Znth vertex newval states))
        by (rewrite HlenUpdated; lia).
      unfold Znth in HnonnegUpdated.
      assert (Hoverflow : nth (Z.to_nat index) (replace_Znth vertex newval states) (-1) = -1).
      { apply nth_overflow. rewrite Zlength_correct in HindexOutUpdated; lia. }
      rewrite Hoverflow in HnonnegUpdated. exfalso. lia.
Qed.

Lemma StateRange_replace_unvisited : forall n states vertex newval,
  0 <= vertex <= n ->
  Znth vertex states 0 = -1 ->
  (forall index, 1 <= index <= n -> -3 <= Znth index states 0 <= 1) ->
  -3 <= newval <= 1 ->
  forall index, 1 <= index <= n ->
    -3 <= Znth index (replace_Znth vertex newval states) 0 <= 1.
Proof.
  intros n states vertex newval HvertexRange Hunvisited HoldRange HnewRange index HindexRange.
  assert (HvertexInStates : 0 <= vertex < Zlength states).
  { destruct (Z_lt_ge_dec vertex (Zlength states)) as [Hlen | Hout].
    - lia.
    - exfalso. unfold Znth in Hunvisited.
      assert (Hoverflow : nth (Z.to_nat vertex) states 0 = 0).
      { apply nth_overflow. rewrite Zlength_correct in Hout; lia. }
      rewrite Hoverflow in Hunvisited. lia. }
  assert (HlenUpdated : Zlength (replace_Znth vertex newval states) = Zlength states).
  { rewrite Zlength_replace_Znth. reflexivity. }
  destruct (Z.eq_dec vertex index) as [Hsame | Hdifferent].
  - subst index.
    rewrite (Znth_replace_Znth_Same 0 states vertex newval HvertexInStates).
    exact HnewRange.
  - destruct (Z_lt_ge_dec index (Zlength states)) as [HindexLen | HindexOut].
    + assert (HindexInStates : 0 <= index < Zlength states) by lia.
      assert (HvertexNeIndex : vertex <> index) by lia.
      rewrite (Znth_replace_Znth_Diff 0 states vertex index newval
        HvertexInStates HindexInStates HvertexNeIndex).
      apply HoldRange; assumption.
    + assert (HindexOutUpdated :
        index >= Zlength (replace_Znth vertex newval states))
        by (rewrite HlenUpdated; lia).
      unfold Znth.
      assert (Hoverflow : nth (Z.to_nat index) (replace_Znth vertex newval states) 0 = 0).
      { apply nth_overflow. rewrite Zlength_correct in HindexOutUpdated; lia. }
      rewrite Hoverflow. lia.
Qed.

Lemma PrefixNonneg_replace_unvisited : forall start vertex states newval,
  0 <= vertex ->
  Znth vertex states 0 = -1 ->
  (forall index, 1 <= index /\ index < start -> 0 <= Znth index states 0) ->
  forall index, 1 <= index /\ index < start ->
    0 <= Znth index (replace_Znth vertex newval states) 0.
Proof.
  intros start vertex states newval HvertexNonneg Hunvisited HoldPrefix index HindexPrefix.
  assert (HvertexInStates : 0 <= vertex < Zlength states).
  { destruct (Z_lt_ge_dec vertex (Zlength states)) as [Hlen | Hout].
    - lia.
    - exfalso. unfold Znth in Hunvisited.
      assert (Hoverflow : nth (Z.to_nat vertex) states 0 = 0).
      { apply nth_overflow. rewrite Zlength_correct in Hout; lia. }
      rewrite Hoverflow in Hunvisited. lia. }
  assert (HlenUpdated : Zlength (replace_Znth vertex newval states) = Zlength states).
  { rewrite Zlength_replace_Znth. reflexivity. }
  destruct (Z.eq_dec vertex index) as [Hsame | Hdifferent].
  - subst index.
    exfalso. specialize (HoldPrefix vertex HindexPrefix). lia.
  - destruct (Z_lt_ge_dec index (Zlength states)) as [HindexLen | HindexOut].
    + assert (HindexInStates : 0 <= index < Zlength states) by lia.
      assert (HvertexNeIndex : vertex <> index) by lia.
      rewrite (Znth_replace_Znth_Diff 0 states vertex index newval
        HvertexInStates HindexInStates HvertexNeIndex).
      apply HoldPrefix; assumption.
    + assert (HindexOutUpdated :
        index >= Zlength (replace_Znth vertex newval states))
        by (rewrite HlenUpdated; lia).
      unfold Znth.
      assert (Hoverflow : nth (Z.to_nat index) (replace_Znth vertex newval states) 0 = 0).
      { apply nth_overflow. rewrite Zlength_correct in HindexOutUpdated; lia. }
      rewrite Hoverflow. lia.
Qed.

Definition PathSign (prefix total : Z) : Z :=
  if prefix =? total then 1 else -1.

Lemma PathSign_mul : forall prefix middle total,
  0 <= prefix <= 1 -> 0 <= middle <= 1 -> 0 <= total <= 1 ->
  PathSign prefix middle * PathSign middle total = PathSign prefix total.
Proof.
  intros prefix middle total Hprefix Hmiddle Htotal.
  unfold PathSign.
  destruct (prefix =? middle) eqn:Hpm;
    destruct (middle =? total) eqn:Hmt;
    destruct (prefix =? total) eqn:Hpt;
    try rewrite Z.eqb_eq in *; try rewrite Z.eqb_neq in *; lia.
Qed.

Lemma mod2_add0_eq : forall a b : Z,
  0 <= a <= 1 -> 0 <= b <= 1 ->
  b = (a + 0) mod 2 -> b = a.
Proof.
  intros a b Ha Hb Hmod.
  assert (HaCases : a = 0 \/ a = 1) by lia.
  destruct HaCases as [Ha0 | Ha1]; subst a; vm_compute in Hmod; lia.
Qed.

Lemma mod2_add1_ne : forall a b : Z,
  0 <= a <= 1 -> 0 <= b <= 1 ->
  b = (a + 1) mod 2 -> b <> a.
Proof.
  intros a b Ha Hb Hmod.
  assert (HaCases : a = 0 \/ a = 1) by lia.
  destruct HaCases as [Ha0 | Ha1]; subst a; vm_compute in Hmod; lia.
Qed.

Lemma NegationsAlong_succ : forall expressions path index,
  0 <= index ->
  NegationsAlong expressions path (index + 1) =
    (NegationsAlong expressions path index +
      (if Znth (Znth index path 0) expressions 0 <? 0 then 1 else 0)) mod 2.
Proof.
  intros expressions path index Hindex.
  unfold NegationsAlong.
  assert (Hrange : 0 <= index - 0) by lia.
  rewrite (Zrange_succ_end 0 index Hrange).
  rewrite filter_app, Zlength_app.
  simpl.
  destruct (Znth (Znth index path 0) expressions 0 <? 0) eqn:Htest.
  - rewrite Zlength_cons. simpl.
    set (count := Zlength
      (filter (fun index => Znth (Znth index path 0) expressions 0 <? 0)
        (Zrange 0 index))).
    change (((count + 1) mod 2) = ((count mod 2 + 1) mod 2)).
    rewrite Zplus_mod. simpl. reflexivity.
  - simpl. rewrite !Z.add_0_r. rewrite Z.mod_mod by lia. reflexivity.
Qed.

Lemma CurrentDependencyWalk_value_var : forall n start vertex depth parity
    expressions states path values,
  CurrentDependencyWalk n start vertex depth parity expressions states path ->
  1 <= vertex <= n ->
  0 <= depth ->
  ExpressionFixedPoint n expressions values ->
  forall index,
    0 <= index < depth ->
    Znth (Znth index path 0) values 0 =
      PathSign (NegationsAlong expressions path index) parity *
        Znth vertex values 0.
Proof.
  intros n start vertex depth parity expressions states path values Hwalk
    HvertexRange Hdepth Hfixed index HindexRange.
  destruct Hfixed as [Hvalues Hfacts].
  destruct Hwalk as [_ [_ [_ [Hparity [Hslots _]]]]].
  assert (HparityBounds : 0 <= parity <= 1).
  { pose proof (NegationsAlong_bounds expressions path depth) as Hb. lia. }
  set (offset := Z.to_nat (depth - 1 - index)).
  assert (HoffsetEq : Z.of_nat offset = depth - 1 - index)
    by (unfold offset; apply Z2Nat.id; lia).
  assert (Hgeneral : forall step at_index,
    (step <= offset)%nat ->
    at_index = depth - 1 - Z.of_nat step ->
    0 <= at_index < depth ->
    Znth (Znth at_index path 0) values 0 =
      PathSign (NegationsAlong expressions path at_index) parity *
        Znth vertex values 0).
  { intros step.
    induction step as [|step IH].
    - intros at_index Hstep HatEq HatRange.
      replace at_index with (depth - 1) in * by lia.
      pose proof (Hslots (depth - 1) HatRange) as Hslot.
      destruct Hslot as [HnodeRange [_ Hnext]].
      assert (HnotLt : depth - 1 + 1 <? depth = false) by
        (apply Z.ltb_nlt; lia).
      rewrite HnotLt in Hnext.
      assert (HexprVar : Znth (Znth (depth - 1) path 0) expressions 0 =
          if Znth (Znth (depth - 1) path 0) expressions 0 <? 0
          then - vertex else vertex).
      { destruct (Z_lt_ge_dec (Znth (Znth (depth - 1) path 0) expressions 0) 0)
          as [Hneg | Hnonneg].
        - assert (Htest : Znth (Znth (depth - 1) path 0) expressions 0 <? 0 = true) by (apply Z.ltb_lt; exact Hneg).
          rewrite Htest.
          assert (Habs : Z.abs (Znth (Znth (depth - 1) path 0) expressions 0) =
                         - Znth (Znth (depth - 1) path 0) expressions 0) by (apply Z.abs_neq; lia).
          lia.
        - assert (Htest : Znth (Znth (depth - 1) path 0) expressions 0 <? 0 = false) by (apply Z.ltb_ge; lia).
          rewrite Htest.
          assert (Habs : Z.abs (Znth (Znth (depth - 1) path 0) expressions 0) =
                         Znth (Znth (depth - 1) path 0) expressions 0) by (apply Z.abs_eq; lia).
          lia. }
      specialize (Hfacts (Znth (depth - 1) path 0) HnodeRange).
      rewrite Hfacts.
      rewrite HexprVar.
      pose proof (NegationsAlong_bounds expressions path (depth - 1)) as HprefBounds.
      pose proof (NegationsAlong_succ expressions path (depth - 1) (ltac:(lia))) as Hsucc.
      replace (depth - 1 + 1) with depth in Hsucc by lia.
      destruct (Znth (Znth (depth - 1) path 0) expressions 0 <? 0) eqn:Hneg.
      + rewrite OperandValue_neg_var by lia.
        replace (- (- vertex)) with vertex by lia.
        rewrite Hsucc in Hparity.
        assert (Hdiff := mod2_add1_ne (NegationsAlong expressions path (depth - 1)) parity
          HprefBounds HparityBounds Hparity).
        unfold PathSign.
        destruct (NegationsAlong expressions path (depth - 1) =? parity) eqn:Heq;
          [rewrite Z.eqb_eq in Heq; lia | ring].
      + rewrite OperandValue_self by lia.
        rewrite Hsucc in Hparity.
        assert (Hsame := mod2_add0_eq (NegationsAlong expressions path (depth - 1)) parity
          HprefBounds HparityBounds Hparity).
        unfold PathSign.
        destruct (NegationsAlong expressions path (depth - 1) =? parity) eqn:Heq;
          [ring | rewrite Z.eqb_neq in Heq; lia].
    - intros at_index Hstep HatEq HatRange.
      assert (HprevIndex : 0 <= at_index + 1 < depth) by lia.
      assert (HprevEq : at_index + 1 = depth - 1 - Z.of_nat step) by
        (rewrite HatEq; simpl; lia).
      assert (HstepLe : (step <= offset)%nat) by lia.
      assert (Hrec := IH (at_index + 1) HstepLe HprevEq HprevIndex).
      pose proof (Hslots at_index HatRange) as Hslot.
      destruct Hslot as [HnodeRange [_ Hnext]].
      assert (HnextLt : at_index + 1 <? depth = true) by
        (apply Z.ltb_lt; lia).
      rewrite HnextLt in Hnext.
      assert (HexprVar : Znth (Znth at_index path 0) expressions 0 =
          if Znth (Znth at_index path 0) expressions 0 <? 0
          then - Znth (at_index + 1) path 0
          else Znth (at_index + 1) path 0).
      { destruct (Z_lt_ge_dec (Znth (Znth at_index path 0) expressions 0) 0)
          as [Hneg | Hnonneg].
        - assert (Htest : Znth (Znth at_index path 0) expressions 0 <? 0 = true) by (apply Z.ltb_lt; exact Hneg).
          rewrite Htest.
          assert (Habs : Z.abs (Znth (Znth at_index path 0) expressions 0) =
                         - Znth (Znth at_index path 0) expressions 0) by (apply Z.abs_neq; lia).
          lia.
        - assert (Htest : Znth (Znth at_index path 0) expressions 0 <? 0 = false) by (apply Z.ltb_ge; lia).
          rewrite Htest.
          assert (Habs : Z.abs (Znth (Znth at_index path 0) expressions 0) =
                         Znth (Znth at_index path 0) expressions 0) by (apply Z.abs_eq; lia).
          lia. }
      specialize (Hfacts (Znth at_index path 0) HnodeRange).
      rewrite Hfacts.
      rewrite HexprVar.
      pose proof (NegationsAlong_bounds expressions path at_index) as HprefBounds.
      pose proof (NegationsAlong_bounds expressions path (at_index + 1)) as HmidBounds.
      pose proof (NegationsAlong_succ expressions path at_index (ltac:(lia))) as Hsucc.
      destruct (Znth (Znth at_index path 0) expressions 0 <? 0) eqn:Hneg.
      + assert (HnextSlot := Hslots (at_index + 1) HprevIndex).
        destruct HnextSlot as [HnextRange _].
        rewrite OperandValue_neg_var by lia.
        replace (- (- Znth (at_index + 1) path 0)) with (Znth (at_index + 1) path 0) by lia.
        rewrite Hrec.
        assert (Hdiff := mod2_add1_ne (NegationsAlong expressions path at_index)
          (NegationsAlong expressions path (at_index + 1)) HprefBounds HmidBounds Hsucc).
        assert (HsignEdge : PathSign (NegationsAlong expressions path at_index)
                                      (NegationsAlong expressions path (at_index + 1)) = -1).
        { unfold PathSign.
          destruct (NegationsAlong expressions path at_index =?
                    NegationsAlong expressions path (at_index + 1)) eqn:Heq;
            [rewrite Z.eqb_eq in Heq; lia | reflexivity]. }
        rewrite <- (PathSign_mul (NegationsAlong expressions path at_index)
              (NegationsAlong expressions path (at_index + 1)) parity
              HprefBounds HmidBounds HparityBounds).
        rewrite HsignEdge. ring.
      + assert (HnextSlot := Hslots (at_index + 1) HprevIndex).
        destruct HnextSlot as [HnextRange _].
        rewrite OperandValue_self by lia.
        rewrite Hrec.
        assert (Hsame := mod2_add0_eq (NegationsAlong expressions path at_index)
          (NegationsAlong expressions path (at_index + 1)) HprefBounds HmidBounds Hsucc).
        assert (HsignEdge : PathSign (NegationsAlong expressions path at_index)
                                      (NegationsAlong expressions path (at_index + 1)) = 1).
        { unfold PathSign.
          destruct (NegationsAlong expressions path at_index =?
                    NegationsAlong expressions path (at_index + 1)) eqn:Heq;
            [reflexivity | rewrite Z.eqb_neq in Heq; lia]. }
        rewrite <- (PathSign_mul (NegationsAlong expressions path at_index)
              (NegationsAlong expressions path (at_index + 1)) parity
              HprefBounds HmidBounds HparityBounds).
        rewrite HsignEdge. ring. }
  assert (HindexEq : index = depth - 1 - Z.of_nat offset) by lia.
  specialize (Hgeneral offset index (ltac:(lia)) HindexEq HindexRange).
  exact Hgeneral.
Qed.

Lemma CurrentDependencyWalk_value_U : forall n start vertex depth parity
    expressions states path values,
  CurrentDependencyWalk n start vertex depth parity expressions states path ->
  vertex = 0 ->
  0 <= depth ->
  ExpressionFixedPoint n expressions values ->
  forall index,
    0 <= index < depth ->
    Znth (Znth index path 0) values 0 = 0.
Proof.
  intros n start vertex depth parity expressions states path values Hwalk Hvertex
    Hdepth Hfixed index HindexRange.
  destruct Hfixed as [Hvalues Hfacts].
  destruct Hwalk as [_ [_ [_ [_ [Hslots _]]]]].
  set (offset := Z.to_nat (depth - 1 - index)).
  assert (HoffsetEq : Z.of_nat offset = depth - 1 - index)
    by (unfold offset; apply Z2Nat.id; lia).
  assert (Hgeneral : forall step at_index,
    (step <= offset)%nat ->
    at_index = depth - 1 - Z.of_nat step ->
    0 <= at_index < depth ->
    Znth (Znth at_index path 0) values 0 = 0).
  { intros step. induction step as [|step IH].
    - intros at_index Hstep HatEq HatRange.
      replace at_index with (depth - 1) in * by lia.
      pose proof (Hslots (depth - 1) HatRange) as Hslot.
      destruct Hslot as [HnodeRange [_ Hnext]].
      assert (HnotLt : depth - 1 + 1 <? depth = false) by
        (apply Z.ltb_nlt; lia).
      rewrite HnotLt, Hvertex in Hnext.
      assert (HexprZero : Znth (Znth (depth - 1) path 0) expressions 0 = 0) by lia.
      specialize (Hfacts (Znth (depth - 1) path 0) HnodeRange).
      rewrite HexprZero, OperandValue_const_zero in Hfacts.
      exact Hfacts.
    - intros at_index Hstep HatEq HatRange.
      assert (HprevIndex : 0 <= at_index + 1 < depth) by lia.
      assert (HprevEq : at_index + 1 = depth - 1 - Z.of_nat step) by
        (rewrite HatEq; simpl; lia).
      assert (HstepLe : (step <= offset)%nat) by lia.
      assert (Hrec := IH (at_index + 1) HstepLe HprevEq HprevIndex).
      pose proof (Hslots at_index HatRange) as Hslot.
      destruct Hslot as [HnodeRange [_ Hnext]].
      assert (HnextLt : at_index + 1 <? depth = true) by
        (apply Z.ltb_lt; lia).
      rewrite HnextLt in Hnext.
      assert (HexprVar : Znth (Znth at_index path 0) expressions 0 =
          if Znth (Znth at_index path 0) expressions 0 <? 0
          then - Znth (at_index + 1) path 0
          else Znth (at_index + 1) path 0).
      { destruct (Z_lt_ge_dec (Znth (Znth at_index path 0) expressions 0) 0)
          as [Hneg | Hnonneg].
        - assert (Htest : Znth (Znth at_index path 0) expressions 0 <? 0 = true) by (apply Z.ltb_lt; exact Hneg).
          rewrite Htest.
          assert (Habs : Z.abs (Znth (Znth at_index path 0) expressions 0) =
                         - Znth (Znth at_index path 0) expressions 0) by (apply Z.abs_neq; lia).
          lia.
        - assert (Htest : Znth (Znth at_index path 0) expressions 0 <? 0 = false) by (apply Z.ltb_ge; lia).
          rewrite Htest.
          assert (Habs : Z.abs (Znth (Znth at_index path 0) expressions 0) =
                         Znth (Znth at_index path 0) expressions 0) by (apply Z.abs_eq; lia).
          lia. }
      specialize (Hfacts (Znth at_index path 0) HnodeRange).
      rewrite Hfacts.
      rewrite HexprVar.
      destruct (Znth (Znth at_index path 0) expressions 0 <? 0) eqn:Hneg.
      + assert (HnextSlot := Hslots (at_index + 1) HprevIndex).
        destruct HnextSlot as [HnextRange _].
        rewrite OperandValue_neg_var by lia.
        replace (- (- Znth (at_index + 1) path 0)) with (Znth (at_index + 1) path 0) by lia.
        rewrite Hrec. ring.
      + assert (HnextSlot := Hslots (at_index + 1) HprevIndex).
        destruct HnextSlot as [HnextRange _].
        rewrite OperandValue_self by lia.
        exact Hrec. }
  assert (HindexEq : index = depth - 1 - Z.of_nat offset) by lia.
  specialize (Hgeneral offset index (ltac:(lia)) HindexEq HindexRange).
  exact Hgeneral.
Qed.

Lemma CurrentDependencyWalk_value_const_pos : forall n start vertex depth parity
    known_constant expressions states path values,
  CurrentDependencyWalk n start vertex depth parity expressions states path ->
  known_constant = n + 1 ->
  vertex = known_constant ->
  1 <= n ->
  0 <= depth ->
  ExpressionFixedPoint n expressions values ->
  forall index,
    0 <= index < depth ->
    Znth (Znth index path 0) values 0 =
      PathSign (NegationsAlong expressions path index) parity * 1.
Proof.
  intros n start vertex depth parity known_constant expressions states path values Hwalk
    Hknown Hvertex Hn Hdepth Hfixed index HindexRange.
  destruct Hfixed as [Hvalues Hfacts].
  destruct Hwalk as [_ [_ [_ [Hparity [Hslots _]]]]].
  assert (HparityBounds : 0 <= parity <= 1).
  { pose proof (NegationsAlong_bounds expressions path depth) as Hb. lia. }
  set (offset := Z.to_nat (depth - 1 - index)).
  assert (Hgeneral : forall step at_index,
    (step <= offset)%nat ->
    at_index = depth - 1 - Z.of_nat step ->
    0 <= at_index < depth ->
    Znth (Znth at_index path 0) values 0 =
      PathSign (NegationsAlong expressions path at_index) parity * 1).
  { intros step. induction step as [|step IH].
    - intros at_index Hstep HatEq HatRange.
      replace at_index with (depth - 1) in * by lia.
      pose proof (Hslots (depth - 1) HatRange) as Hslot.
      destruct Hslot as [HnodeRange [_ Hnext]].
      assert (HnotLt : depth - 1 + 1 <? depth = false) by (apply Z.ltb_nlt; lia).
      rewrite HnotLt, Hvertex, Hknown in Hnext.
      specialize (Hfacts (Znth (depth - 1) path 0) HnodeRange).
      rewrite Hfacts.
      pose proof (NegationsAlong_bounds expressions path (depth - 1)) as HprefBounds.
      pose proof (NegationsAlong_succ expressions path (depth - 1) (ltac:(lia))) as Hsucc.
      replace (depth - 1 + 1) with depth in Hsucc by lia.
      destruct (Znth (Znth (depth - 1) path 0) expressions 0 <? 0) eqn:Hneg.
      + assert (HexprConst : Znth (Znth (depth - 1) path 0) expressions 0 = -(n + 1)).
        { assert (Habs : Z.abs (Znth (Znth (depth - 1) path 0) expressions 0) =
                         - Znth (Znth (depth - 1) path 0) expressions 0) by
            (apply Z.abs_neq; lia).
          lia. }
        rewrite HexprConst.
        rewrite OperandValue_const_neg by lia.
        rewrite Hsucc in Hparity.
        assert (Hdiff := mod2_add1_ne (NegationsAlong expressions path (depth - 1)) parity
          HprefBounds HparityBounds Hparity).
        unfold PathSign.
        destruct (NegationsAlong expressions path (depth - 1) =? parity) eqn:Heq;
          [rewrite Z.eqb_eq in Heq; lia | ring].
      + assert (HexprConst : Znth (Znth (depth - 1) path 0) expressions 0 = n + 1).
        { assert (Habs : Z.abs (Znth (Znth (depth - 1) path 0) expressions 0) =
                         Znth (Znth (depth - 1) path 0) expressions 0) by
            (apply Z.abs_eq; lia).
          lia. }
        rewrite HexprConst.
        rewrite OperandValue_const_pos by lia.
        rewrite Hsucc in Hparity.
        assert (Hsame := mod2_add0_eq (NegationsAlong expressions path (depth - 1)) parity
          HprefBounds HparityBounds Hparity).
        unfold PathSign.
        destruct (NegationsAlong expressions path (depth - 1) =? parity) eqn:Heq;
          [ring | rewrite Z.eqb_neq in Heq; lia].
    - intros at_index Hstep HatEq HatRange.
      assert (HprevIndex : 0 <= at_index + 1 < depth) by lia.
      assert (HprevEq : at_index + 1 = depth - 1 - Z.of_nat step) by
        (rewrite HatEq; simpl; lia).
      assert (HstepLe : (step <= offset)%nat) by lia.
      assert (Hrec := IH (at_index + 1) HstepLe HprevEq HprevIndex).
      pose proof (Hslots at_index HatRange) as Hslot.
      destruct Hslot as [HnodeRange [_ Hnext]].
      assert (HnextLt : at_index + 1 <? depth = true) by (apply Z.ltb_lt; lia).
      rewrite HnextLt in Hnext.
      assert (HexprVar : Znth (Znth at_index path 0) expressions 0 =
          if Znth (Znth at_index path 0) expressions 0 <? 0
          then - Znth (at_index + 1) path 0
          else Znth (at_index + 1) path 0).
      { destruct (Z_lt_ge_dec (Znth (Znth at_index path 0) expressions 0) 0)
          as [Hneg | Hnonneg].
        - assert (Htest : Znth (Znth at_index path 0) expressions 0 <? 0 = true) by (apply Z.ltb_lt; exact Hneg).
          rewrite Htest.
          assert (Habs : Z.abs (Znth (Znth at_index path 0) expressions 0) =
                         - Znth (Znth at_index path 0) expressions 0) by (apply Z.abs_neq; lia).
          lia.
        - assert (Htest : Znth (Znth at_index path 0) expressions 0 <? 0 = false) by (apply Z.ltb_ge; lia).
          rewrite Htest.
          assert (Habs : Z.abs (Znth (Znth at_index path 0) expressions 0) =
                         Znth (Znth at_index path 0) expressions 0) by (apply Z.abs_eq; lia).
          lia. }
      specialize (Hfacts (Znth at_index path 0) HnodeRange).
      rewrite Hfacts.
      rewrite HexprVar.
      pose proof (NegationsAlong_bounds expressions path at_index) as HprefBounds.
      pose proof (NegationsAlong_bounds expressions path (at_index + 1)) as HmidBounds.
      pose proof (NegationsAlong_succ expressions path at_index (ltac:(lia))) as Hsucc.
      destruct (Znth (Znth at_index path 0) expressions 0 <? 0) eqn:Hneg.
      + assert (HnextSlot := Hslots (at_index + 1) HprevIndex).
        destruct HnextSlot as [HnextRange _].
        rewrite OperandValue_neg_var by lia.
        replace (- (- Znth (at_index + 1) path 0)) with (Znth (at_index + 1) path 0) by lia.
        rewrite Hrec.
        assert (Hdiff := mod2_add1_ne (NegationsAlong expressions path at_index)
          (NegationsAlong expressions path (at_index + 1)) HprefBounds HmidBounds Hsucc).
        assert (HsignEdge : PathSign (NegationsAlong expressions path at_index)
                                      (NegationsAlong expressions path (at_index + 1)) = -1).
        { unfold PathSign.
          destruct (NegationsAlong expressions path at_index =?
                    NegationsAlong expressions path (at_index + 1)) eqn:Heq;
            [rewrite Z.eqb_eq in Heq; lia | reflexivity]. }
        rewrite <- (PathSign_mul (NegationsAlong expressions path at_index)
              (NegationsAlong expressions path (at_index + 1)) parity
              HprefBounds HmidBounds HparityBounds).
        rewrite HsignEdge. ring.
      + assert (HnextSlot := Hslots (at_index + 1) HprevIndex).
        destruct HnextSlot as [HnextRange _].
        rewrite OperandValue_self by lia.
        rewrite Hrec.
        assert (Hsame := mod2_add0_eq (NegationsAlong expressions path at_index)
          (NegationsAlong expressions path (at_index + 1)) HprefBounds HmidBounds Hsucc).
        assert (HsignEdge : PathSign (NegationsAlong expressions path at_index)
                                      (NegationsAlong expressions path (at_index + 1)) = 1).
        { unfold PathSign.
          destruct (NegationsAlong expressions path at_index =?
                    NegationsAlong expressions path (at_index + 1)) eqn:Heq;
            [reflexivity | rewrite Z.eqb_neq in Heq; lia]. }
        rewrite <- (PathSign_mul (NegationsAlong expressions path at_index)
              (NegationsAlong expressions path (at_index + 1)) parity
              HprefBounds HmidBounds HparityBounds).
        rewrite HsignEdge. ring. }
  assert (HindexEq : index = depth - 1 - Z.of_nat offset) by
    (unfold offset; rewrite Z2Nat.id by lia; lia).
  specialize (Hgeneral offset index (ltac:(lia)) HindexEq HindexRange).
  exact Hgeneral.
Qed.

Lemma CurrentDependencyWalk_Unwinding : forall n start vertex depth parity flag
    expressions states path,
  CurrentDependencyWalk n start vertex depth parity expressions states path ->
  (forall index, 0 <= index < depth ->
    (flag = 1 <-> ForcedUnknown n expressions (Znth index path 0))) ->
  UnwindingClassification n depth flag expressions states path.
Proof.
  intros n start vertex depth parity flag expressions states path Hwalk Hflag.
  destruct Hwalk as [_ [_ [Hnodup [_ [Hslots Hextra]]]]].
  unfold UnwindingClassification.
  split.
  - exact Hnodup.
  - split.
    + intros index Hindex.
      specialize (Hslots index Hindex).
      destruct Hslots as [Hrange [Hstate _]].
      pose proof (NegationsAlong_bounds expressions path index) as Hbound.
      specialize (Hflag index Hindex).
      split.
      * exact Hrange.
      * split.
        -- lia.
        -- exact Hflag.
    + exact Hextra.
Qed.

Lemma CurrentDependencyWalk_Unwinding_forced : forall n start vertex depth parity
    expressions states path,
  CurrentDependencyWalk n start vertex depth parity expressions states path ->
  (forall index, 0 <= index < depth ->
    ForcedUnknown n expressions (Znth index path 0)) ->
  UnwindingClassification n depth 1 expressions states path.
Proof.
  intros n start vertex depth parity expressions states path Hwalk Hforced.
  refine (CurrentDependencyWalk_Unwinding n start vertex depth parity 1
    expressions states path Hwalk _).
  intros index Hindex.
  split.
  - intro HflagOne.
    apply Hforced.
    exact Hindex.
  - intro HforcedOne.
    reflexivity.
Qed.

Lemma CurrentDependencyWalk_Unwinding_nonforced : forall n start vertex depth parity
    expressions states path,
  CurrentDependencyWalk n start vertex depth parity expressions states path ->
  (forall index, 0 <= index < depth ->
    ~ ForcedUnknown n expressions (Znth index path 0)) ->
  UnwindingClassification n depth 0 expressions states path.
Proof.
  intros n start vertex depth parity expressions states path Hwalk Hnot.
  refine (CurrentDependencyWalk_Unwinding n start vertex depth parity 0
    expressions states path Hwalk _).
  intros index Hindex.
  split.
  - intro H01.
    exfalso.
    lia.
  - intro Hforced.
    exfalso.
    exact (Hnot index Hindex Hforced).
Qed.

Lemma PathSign_mul_zero : forall prefix total value : Z,
  0 = PathSign prefix total * value -> value = 0.
Proof.
  intros prefix total value Hmul.
  unfold PathSign in Hmul.
  destruct (prefix =? total) eqn:Heq.
  - assert (Hvalue : 0 = value).
    { replace (1 * value) with value in Hmul by ring.
      exact Hmul. }
    lia.
  - assert (Hvalue : 0 = - value).
    { replace (-1 * value) with (- value) in Hmul by ring.
      exact Hmul. }
    lia.
Qed.

Lemma CurrentDependencyWalk_forced_var : forall n start vertex depth parity
    expressions states path,
  CurrentDependencyWalk n start vertex depth parity expressions states path ->
  1 <= vertex <= n ->
  0 <= depth ->
  ForcedUnknown n expressions vertex ->
  forall index, 0 <= index < depth ->
    ForcedUnknown n expressions (Znth index path 0).
Proof.
  intros n start vertex depth parity expressions states path Hwalk HvertexRange Hdepth
    Hterminal index HindexRange.
  unfold ForcedUnknown.
  intros values Hfixed.
  pose proof (CurrentDependencyWalk_value_var n start vertex depth parity expressions states path
    values Hwalk HvertexRange Hdepth Hfixed index HindexRange) as Hvalue.
  pose proof (Hterminal values Hfixed) as Hzero.
  rewrite Hvalue.
  rewrite Hzero.
  ring.
Qed.

Lemma CurrentDependencyWalk_nonforced_var : forall n start vertex depth parity
    expressions states path,
  CurrentDependencyWalk n start vertex depth parity expressions states path ->
  1 <= vertex <= n ->
  0 <= depth ->
  ~ ForcedUnknown n expressions vertex ->
  forall index, 0 <= index < depth ->
    ~ ForcedUnknown n expressions (Znth index path 0).
Proof.
  intros n start vertex depth parity expressions states path Hwalk HvertexRange Hdepth
    Hterminal index HindexRange.
  intro HforcedIndex.
  apply Hterminal.
  unfold ForcedUnknown.
  intros values Hfixed.
  pose proof (CurrentDependencyWalk_value_var n start vertex depth parity expressions states path
    values Hwalk HvertexRange Hdepth Hfixed index HindexRange) as Hvalue.
  pose proof (HforcedIndex values Hfixed) as Hzero.
  rewrite Hzero in Hvalue.
  exact (PathSign_mul_zero (NegationsAlong expressions path index) parity
    (Znth vertex values 0) Hvalue).
Qed.

Lemma CurrentDependencyWalk_forced_odd : forall n start vertex depth parity
    expressions states path,
  CurrentDependencyWalk n start vertex depth parity expressions states path ->
  1 <= vertex <= n ->
  0 <= depth ->
  Znth vertex states (-1) < -1 ->
  Znth vertex states (-1) <> -2 - parity ->
  forall index, 0 <= index < depth ->
    ForcedUnknown n expressions (Znth index path 0).
Proof.
  intros n start vertex depth parity expressions states path Hwalk HvertexRange Hdepth
    Hactive Hmismatch index HindexRange.
  pose proof Hwalk as HwalkCopy.
  destruct Hwalk as [_ [_ [_ [Hparity [Hslots Hextra]]]]].
  pose proof (Hextra vertex HvertexRange Hactive) as HvertexIn.
  destruct (In_sublist0_index path depth vertex Hdepth HvertexIn)
    as [terminalIndex [HterminalRange HterminalPath]].
  pose proof (Hslots terminalIndex HterminalRange) as HterminalSlot.
  destruct HterminalSlot as [HterminalNodeRange [HterminalState _]].
  rewrite HterminalPath in HterminalState.
  assert (HparityNeq : NegationsAlong expressions path terminalIndex <> parity).
  { intro HparityEq.
    apply Hmismatch.
    rewrite HterminalState.
    rewrite HparityEq.
    reflexivity. }
  unfold ForcedUnknown.
  intros values Hfixed.
  pose proof (CurrentDependencyWalk_value_var n start vertex depth parity expressions states path
    values HwalkCopy HvertexRange Hdepth Hfixed terminalIndex HterminalRange) as Hcycle.
  rewrite HterminalPath in Hcycle.
  assert (HcycleSign : PathSign (NegationsAlong expressions path terminalIndex) parity = -1).
  { unfold PathSign.
    destruct (NegationsAlong expressions path terminalIndex =? parity) eqn:Heq.
    - rewrite Z.eqb_eq in Heq.
      contradiction.
    - reflexivity. }
  rewrite HcycleSign in Hcycle.
  assert (HvertexZero : Znth vertex values 0 = 0) by lia.
  pose proof (CurrentDependencyWalk_value_var n start vertex depth parity expressions states path
    values HwalkCopy HvertexRange Hdepth Hfixed index HindexRange) as Hvalue.
  rewrite HvertexZero in Hvalue.
  rewrite Hvalue.
  ring.
Qed.



Lemma StateRange_replace_arbitrary : forall n states vertex newval,
  Zlength states = n + 1 ->
  0 <= vertex <= n ->
  (forall index, 1 <= index <= n -> -3 <= Znth index states 0 <= 1) ->
  -3 <= newval <= 1 ->
  forall index, 1 <= index <= n ->
    -3 <= Znth index (replace_Znth vertex newval states) 0 <= 1.
Proof.
  intros n states vertex newval Hlen HvertexRange Hold Hnew index HindexRange.
  assert (HvertexIn : 0 <= vertex < Zlength states) by lia.
  assert (HindexIn : 0 <= index < Zlength states) by lia.
  destruct (Z.eq_dec vertex index) as [Hsame | Hdiff].
  - subst index.
    rewrite (Znth_replace_Znth_Same 0 states vertex newval HvertexIn).
    exact Hnew.
  - rewrite (Znth_replace_Znth_Diff 0 states vertex index newval HvertexIn HindexIn
      ltac:(intro Heq; apply Hdiff; lia)).
    apply Hold. exact HindexRange.
Qed.

Lemma PrefixNonneg_replace_outside : forall start vertex states newval,
  0 <= vertex < Zlength states ->
  0 <= newval ->
  ~ (1 <= vertex /\ vertex < start) ->
  (forall index, 1 <= index /\ index < start -> 0 <= Znth index states 0) ->
  forall index, 1 <= index /\ index < start ->
    0 <= Znth index (replace_Znth vertex newval states) 0.
Proof.
  intros start vertex states newval HvertexIn HnewNonneg Houtside Hold index HindexPrefix.
  destruct (Z.eq_dec vertex index) as [Hsame | Hdiff].
  - subst index. exfalso. apply Houtside. exact HindexPrefix.
  - destruct (Z_lt_ge_dec index (Zlength states)) as [HindexLen | HindexOut].
    + assert (HindexIn : 0 <= index < Zlength states) by lia.
      rewrite (Znth_replace_Znth_Diff 0 states vertex index newval HvertexIn HindexIn Hdiff).
      apply Hold. exact HindexPrefix.
    + assert (HlenUpdated : Zlength (replace_Znth vertex newval states) = Zlength states)
        by (rewrite Zlength_replace_Znth; reflexivity).
      assert (HindexOutUpdated : index >= Zlength (replace_Znth vertex newval states))
        by (rewrite HlenUpdated; lia).
      unfold Znth.
      assert (Hoverflow : nth (Z.to_nat index) (replace_Znth vertex newval states) 0 = 0).
      { apply nth_overflow. rewrite Zlength_correct in HindexOutUpdated; lia. }
      rewrite Hoverflow. lia.
Qed.

Lemma ClassifiedVariables_replace_active : forall n expressions states vertex flag,
  Zlength states = n + 1 ->
  1 <= vertex <= n ->
  Znth vertex states (-1) < -1 ->
  0 <= flag <= 1 ->
  (flag = 1 <-> ForcedUnknown n expressions vertex) ->
  ClassifiedVariables n expressions states ->
  ClassifiedVariables n expressions (replace_Znth vertex flag states).
Proof.
  intros n expressions states vertex flag Hlen HvertexRange Hactive HflagBounds HflagIff
    Hclassified.
  assert (HvertexIn : 0 <= vertex < Zlength states) by lia.
  unfold ClassifiedVariables. intros index HindexRange HnonnegUpdated.
  destruct (Z.eq_dec vertex index) as [Hsame | Hdiff].
  - subst index.
    rewrite (Znth_replace_Znth_Same (-1) states vertex flag HvertexIn) in HnonnegUpdated.
    rewrite (Znth_replace_Znth_Same (-1) states vertex flag HvertexIn).
    destruct (Z.eq_dec flag 1) as [Hf1 | Hf0].
    + subst flag.
      split.
      * intro Htrue. exact (proj1 HflagIff Htrue).
      * intro Hforced. reflexivity.
    + assert (Hflag0 : flag = 0) by lia. subst flag.
      split.
      * intro H01. lia.
      * intro Hforced.
        exfalso.
        assert (Hfalse : (0 : Z) = 1) by (exact (proj2 HflagIff Hforced)).
        lia.
  - assert (HindexIn : 0 <= index < Zlength states) by lia.
    rewrite (Znth_replace_Znth_Diff (-1) states vertex index flag HvertexIn HindexIn
      ltac:(intro Heq; apply Hdiff; lia)) in HnonnegUpdated.
    rewrite (Znth_replace_Znth_Diff (-1) states vertex index flag HvertexIn HindexIn
      ltac:(intro Heq; apply Hdiff; lia)).
    exact (Hclassified index HindexRange HnonnegUpdated).
Qed.


Lemma filter_true_add_one : forall {A : Type} (values : list A) element
    (oldTest newTest : A -> bool),
  NoDup values ->
  In element values ->
  oldTest element = false ->
  newTest element = true ->
  (forall other, In other values -> other <> element -> newTest other = oldTest other) ->
  Zlength (filter newTest values) = Zlength (filter oldTest values) + 1.
Proof.
  induction values as [|head tail IH]; intros element oldTest newTest Hnodup Hin Hold Hnew Hdiff.
  - contradiction.
  - inversion Hnodup as [|head' tail' HnotHead HnodupTail]; subst.
    destruct Hin as [Hhead | Htail].
      * subst element.
        cbn [filter]. rewrite Hnew, Hold.
        assert (HtailExt : forall other, In other tail -> newTest other = oldTest other).
        { intros other Hother.
          apply Hdiff.
          - right. exact Hother.
          - intro Heq. subst other. contradiction. }
        pose proof (Zlength_filter_ext_in tail newTest oldTest HtailExt) as HlenTail.
        repeat rewrite Zlength_cons.
        rewrite HlenTail. lia.
      * assert (HheadDiff : head <> element) by (intro Heq; subst element; contradiction).
        assert (HheadTest : newTest head = oldTest head) by
          (apply Hdiff; [left; reflexivity | exact HheadDiff]).
        cbn [filter]. rewrite HheadTest.
        destruct (oldTest head) eqn:HoldHead.
        -- repeat rewrite Zlength_cons.
           assert (HtailExt : forall other, In other tail -> other <> element ->
                              newTest other = oldTest other).
           { intros other Hother Hne.
             apply Hdiff; [right; exact Hother | exact Hne]. }
           assert (Hres := IH element oldTest newTest HnodupTail Htail Hold Hnew HtailExt).
           lia.
        -- assert (HtailExt : forall other, In other tail -> other <> element ->
                              newTest other = oldTest other).
           { intros other Hother Hne.
             apply Hdiff; [right; exact Hother | exact Hne]. }
           exact (IH element oldTest newTest HnodupTail Htail Hold Hnew HtailExt).
Qed.


Lemma ClassifiedUnknownCount_replace_active_zero : forall n states vertex,
  1 <= vertex <= n ->
  Zlength states = n + 1 ->
  Znth vertex states (-1) < -1 ->
  ClassifiedUnknownCount n (replace_Znth vertex 0 states) =
  ClassifiedUnknownCount n states.
Proof.
  intros n states vertex HvertexRange Hlen Hactive.
  assert (HvertexIn : 0 <= vertex < Zlength states) by lia.
  unfold ClassifiedUnknownCount.
  apply Zlength_filter_ext_in.
  intros index HinRangeRaw.
  apply In_Zrange in HinRangeRaw.
  assert (HindexRange : 1 <= index <= n) by lia.
  assert (HindexIn : 0 <= index < Zlength states) by lia.
  destruct (Z.eq_dec index vertex) as [Hsame | Hdiff].
  - subst index.
    rewrite (Znth_replace_Znth_Same (-1) states vertex 0 HvertexIn).
    simpl.
    destruct (Znth vertex states (-1) =? 1) eqn:HoldTest.
    + apply Z.eqb_eq in HoldTest. lia.
    + reflexivity.
  - rewrite (Znth_replace_Znth_Diff (-1) states vertex index 0 HvertexIn HindexIn
      ltac:(intro Heq; apply Hdiff; lia)). reflexivity.
Qed.

Lemma ClassifiedUnknownCount_replace_active_one : forall n states vertex,
  1 <= vertex <= n ->
  Zlength states = n + 1 ->
  Znth vertex states (-1) < -1 ->
  ClassifiedUnknownCount n (replace_Znth vertex 1 states) =
  ClassifiedUnknownCount n states + 1.
Proof.
  intros n states vertex HvertexRange Hlen Hactive.
  assert (HvertexIn : 0 <= vertex < Zlength states) by lia.
  unfold ClassifiedUnknownCount.
  assert (HvertexRangeIn : 1 <= vertex < n + 1) by lia.
  assert (HvertexInRange : In vertex (Zrange 1 (n + 1))) by
    (exact (proj1 (In_Zrange 1 (n + 1) vertex) HvertexRangeIn)).
  assert (HnodupRange : NoDup (Zrange 1 (n + 1))) by apply NoDup_Zrange.
  refine (filter_true_add_one (A := Z) (Zrange 1 (n + 1)) vertex
    (fun index => Znth index states (-1) =? 1)
    (fun index => Znth index (replace_Znth vertex 1 states) (-1) =? 1)
    HnodupRange HvertexInRange _ _ _).
  - destruct (Znth vertex states (-1) =? 1) eqn:HoldTest; auto.
    apply Z.eqb_eq in HoldTest. lia.
  - rewrite (Znth_replace_Znth_Same (-1) states vertex 1 HvertexIn).
    apply Z.eqb_refl.
  - intros index HinRange Hne.
    apply In_Zrange in HinRange.
    assert (HindexIn : 0 <= index < Zlength states) by lia.
    rewrite (Znth_replace_Znth_Diff (-1) states vertex index 1 HvertexIn HindexIn
      ltac:(intro Heq; apply Hne; lia)). reflexivity.
Qed.


Lemma NoDup_nth_eq_index_nat : forall {A : Type} (values : list A) default,
  NoDup values ->
  forall i j, (i < length values)%nat -> (j < length values)%nat ->
    nth i values default = nth j values default -> i = j.
Proof.
  induction values as [|head tail IH]; intros default Hnodup i j Hi Hj Heq; simpl in *.
  - lia.
  - inversion Hnodup as [|head' tail' Hnot Htail]; subst.
    destruct i as [|i]; destruct j as [|j]; simpl in Heq.
    + reflexivity.
    + exfalso. apply Hnot. rewrite Heq. apply nth_In. lia.
    + exfalso. apply Hnot. rewrite <- Heq. apply nth_In. lia.
    + f_equal. apply IH with (default := default); try assumption; try lia.
Qed.

Lemma nth_firstn_same : forall {A : Type} (values : list A) count index default,
  (index < count)%nat ->
  nth index (firstn count values) default = nth index values default.
Proof.
  induction values as [|head tail IH]; intros count index default Hcount; simpl.
  - destruct count; destruct index; reflexivity.
  - destruct count as [|count]; simpl in *; try lia.
    destruct index as [|index]; simpl.
    + reflexivity.
    + apply IH. lia.
Qed.

Lemma Znth_NoDup_ne : forall (values : list Z) depth i j,
  0 <= depth ->
  depth <= Zlength values ->
  NoDup (sublist 0 depth values) ->
  0 <= i < depth ->
  0 <= j < depth ->
  Znth i values 0 = Znth j values 0 ->
  i = j.
Proof.
  intros values depth i j Hdepth Hlen Hnodup Hi Hj Hsame.
  assert (HprefixLen : length (sublist 0 depth values) = Z.to_nat depth).
  { unfold sublist. simpl. rewrite firstn_length.
    assert (HnatLe : (Z.to_nat depth <= length values)%nat).
    { rewrite Zlength_correct in Hlen.
      assert (Hz : Z.of_nat (Z.to_nat depth) <= Z.of_nat (length values)) by
        (rewrite Z2Nat.id by lia; exact Hlen).
      apply Nat2Z.inj_le. exact Hz. }
    apply Nat.min_l. exact HnatLe. }
  assert (HiNat : (Z.to_nat i < length (sublist 0 depth values))%nat).
  { rewrite HprefixLen.
    assert (Hz : Z.of_nat (Z.to_nat i) < Z.of_nat (Z.to_nat depth)) by
      (rewrite !Z2Nat.id by lia; exact (proj2 Hi)).
    apply Nat2Z.inj_lt. exact Hz. }
  assert (HjNat : (Z.to_nat j < length (sublist 0 depth values))%nat).
  { rewrite HprefixLen.
    assert (Hz : Z.of_nat (Z.to_nat j) < Z.of_nat (Z.to_nat depth)) by
      (rewrite !Z2Nat.id by lia; exact (proj2 Hj)).
    apply Nat2Z.inj_lt. exact Hz. }
  unfold Znth in Hsame.
  assert (HsamePrefix : nth (Z.to_nat i) (sublist 0 depth values) 0 =
                        nth (Z.to_nat j) (sublist 0 depth values) 0).
  { unfold sublist at 1 2. simpl.
    rewrite (nth_firstn_same values (Z.to_nat depth) (Z.to_nat i) 0)
      by (assert (Hz : Z.of_nat (Z.to_nat i) < Z.of_nat (Z.to_nat depth)) by
            (rewrite !Z2Nat.id by lia; exact (proj2 Hi));
          apply Nat2Z.inj_lt; exact Hz).
    rewrite (nth_firstn_same values (Z.to_nat depth) (Z.to_nat j) 0)
      by (assert (Hz : Z.of_nat (Z.to_nat j) < Z.of_nat (Z.to_nat depth)) by
            (rewrite !Z2Nat.id by lia; exact (proj2 Hj));
          apply Nat2Z.inj_lt; exact Hz).
    exact Hsame. }
  pose proof (NoDup_nth_eq_index_nat (sublist 0 depth values) 0 Hnodup
    (Z.to_nat i) (Z.to_nat j) HiNat HjNat HsamePrefix) as HnatEq.
  assert (HzEq : Z.of_nat (Z.to_nat i) = Z.of_nat (Z.to_nat j)) by (rewrite HnatEq; reflexivity).
  rewrite !Z2Nat.id in HzEq by lia.
  exact HzEq.
Qed.


Lemma In_sublist0_from_index : forall (values : list Z) index depth default,
  0 <= depth ->
  depth <= Zlength values ->
  0 <= index < depth ->
  In (Znth index values default) (sublist 0 depth values).
Proof.
  intros values index depth default Hdepth Hlen Hindex.
  assert (HprefixLen : length (sublist 0 depth values) = Z.to_nat depth).
  { unfold sublist. simpl. rewrite firstn_length.
    assert (HnatLe : (Z.to_nat depth <= length values)%nat).
    { rewrite Zlength_correct in Hlen.
      assert (Hz : Z.of_nat (Z.to_nat depth) <= Z.of_nat (length values)) by
        (rewrite Z2Nat.id by lia; exact Hlen).
      apply Nat2Z.inj_le. exact Hz. }
    apply Nat.min_l. exact HnatLe. }
  assert (HindexNat : (Z.to_nat index < Z.to_nat depth)%nat).
  { assert (Hz : Z.of_nat (Z.to_nat index) < Z.of_nat (Z.to_nat depth)) by
      (rewrite !Z2Nat.id by lia; exact (proj2 Hindex)).
    apply Nat2Z.inj_lt. exact Hz. }
  unfold sublist. simpl.
  assert (HindexPrefixNat : (Z.to_nat index < length (firstn (Z.to_nat depth) values))%nat)
    by (rewrite firstn_length; rewrite Nat.min_l by
      (rewrite Zlength_correct in Hlen;
       assert (Hz : Z.of_nat (Z.to_nat depth) <= Z.of_nat (length values)) by
         (rewrite Z2Nat.id by lia; exact Hlen);
       apply Nat2Z.inj_le; exact Hz);
      exact HindexNat).
  unfold Znth.
  rewrite <- (nth_firstn_same values (Z.to_nat depth) (Z.to_nat index) default HindexNat).
  apply nth_In. exact HindexPrefixNat.
Qed.

Lemma In_firstn_in : forall {A : Type} (values : list A) count element,
  In element (firstn count values) -> In element values.
Proof.
  induction values as [|head tail IH]; intros count element Hin.
  - destruct count; simpl in Hin; contradiction.
  - destruct count as [|count]; simpl in Hin.
    + contradiction.
    + destruct Hin as [Heq | HinTail].
      * left. exact Heq.
      * right. apply IH with (count := count). exact HinTail.
Qed.

Lemma NoDup_firstn_custom : forall {A : Type} (values : list A) count,
  NoDup values -> NoDup (firstn count values).
Proof.
  induction values as [|head tail IH]; intros count Hnodup.
  - destruct count; simpl; constructor.
  - destruct count as [|count]; simpl.
    + constructor.
    + inversion Hnodup as [|head' tail' Hnot Htail]; subst.
      constructor.
      * intro Hin. apply Hnot. apply In_firstn_in with (count := count). exact Hin.
      * apply IH. exact Htail.
Qed.

Lemma UnwindingClassification_pop : forall n depth flag expressions states path,
  UnwindingClassification n depth flag expressions states path ->
  0 < depth ->
  depth <= n ->
  Zlength states = n + 1 ->
  Zlength path = n ->
  0 <= flag <= 1 ->
  UnwindingClassification n (depth - 1) flag expressions
      (replace_Znth (Znth (depth - 1) path 0) flag states) path /\
  ClassifiedUnknownCount n
      (replace_Znth (Znth (depth - 1) path 0) flag states) =
    ClassifiedUnknownCount n states + flag.
Proof.
  intros n depth flag expressions states path Hunwind HdepthPos HdepthLeN HlenStates HlenPath HflagBounds.
  destruct Hunwind as [Hnodup [Hslots Hextra]].
  set (vertex := Znth (depth - 1) path 0).
  assert (HdepthNonneg : 0 <= depth) by lia.
  assert (HlastRange : 0 <= depth - 1 < depth) by lia.
  pose proof (Hslots (depth - 1) HlastRange) as Hlast.
  destruct Hlast as [HvertexRange [Hactive HflagIff]].
  assert (HvertexInStates : 0 <= vertex < Zlength states) by lia.
  assert (HnatPrefixLe : (Z.to_nat (depth - 1) <= Z.to_nat depth)%nat).
  { assert (Hz : Z.of_nat (Z.to_nat (depth - 1)) <= Z.of_nat (Z.to_nat depth)) by
      (rewrite !Z2Nat.id by lia; lia).
    apply Nat2Z.inj_le. exact Hz. }
  assert (HprefixEq : sublist 0 (depth - 1) path =
      firstn (Z.to_nat (depth - 1)) (sublist 0 depth path)).
  { unfold sublist. simpl. rewrite firstn_firstn.
    rewrite Nat.min_l by exact HnatPrefixLe. reflexivity. }
  assert (HnodupPrefix : NoDup (sublist 0 (depth - 1) path)).
  { rewrite HprefixEq. apply NoDup_firstn_custom. exact Hnodup. }
  split.
  - unfold UnwindingClassification.
    split; [exact HnodupPrefix |].
    split.
    + intros index HindexPrefix.
      pose proof (Hslots index ltac:(lia)) as Hslot.
      destruct Hslot as [HnodeRange [HnodeActive HnodeIff]].
      assert (HindexFull : 0 <= index < depth) by lia.
      assert (HnodeNe : Znth index path 0 <> vertex).
      { intro HsameValue.
        unfold vertex in HsameValue.
        assert (HdepthLen : depth <= Zlength path) by (rewrite HlenPath; exact HdepthLeN).
        pose proof (Znth_NoDup_ne path depth index (depth - 1) HdepthNonneg HdepthLen
          Hnodup HindexFull HlastRange HsameValue) as HindexEq.
        lia. }
      assert (HnodeInStates : 0 <= Znth index path 0 < Zlength states) by lia.
      split; [exact HnodeRange |].
      split.
      * rewrite (Znth_replace_Znth_Diff (-1) states vertex (Znth index path 0) flag
          HvertexInStates HnodeInStates ltac:(intro Heq; apply HnodeNe; symmetry; exact Heq)).
        exact HnodeActive.
      * exact HnodeIff.
    + intros node HnodeRange HnodeActiveUpdated.
      destruct (Z.eq_dec vertex node) as [Hsame | Hdiff].
      * subst node.
        exfalso.
        rewrite (Znth_replace_Znth_Same (-1) states vertex flag HvertexInStates)
          in HnodeActiveUpdated.
        lia.
      * assert (HnodeInStates' : 0 <= node < Zlength states) by lia.
        rewrite (Znth_replace_Znth_Diff (-1) states vertex node flag
          HvertexInStates HnodeInStates' Hdiff) in HnodeActiveUpdated.
        pose proof (Hextra node HnodeRange HnodeActiveUpdated) as HinFull.
        destruct (In_sublist0_index path depth node HdepthNonneg HinFull)
          as [index [HindexFull HindexPath]].
        assert (HindexNeLast : index <> depth - 1).
        { intro HindexEq.
          apply Hdiff.
          unfold vertex.
          rewrite <- HindexPath.
          rewrite HindexEq. reflexivity. }
        assert (HindexPrefix : 0 <= index < depth - 1) by lia.
        rewrite <- HindexPath.
        exact (In_sublist0_from_index path index (depth - 1) 0
          (ltac:(lia)) (ltac:(rewrite HlenPath; lia)) HindexPrefix).
  - destruct (Z.eq_dec flag 0) as [HflagZero | HflagNotZero].
    + subst flag.
      pose proof (ClassifiedUnknownCount_replace_active_zero n states vertex
        HvertexRange HlenStates Hactive) as Hcount.
      rewrite Hcount. lia.
    + assert (HflagOne : flag = 1) by lia. subst flag.
      apply ClassifiedUnknownCount_replace_active_one; try assumption.
Qed.


Lemma Zlength_filter_le : forall {A : Type} (values : list A) (test : A -> bool),
  Zlength (filter test values) <= Zlength values.
Proof.
  induction values as [|head tail IH]; intros test; simpl.
  - lia.
  - destruct (test head) eqn:Htest.
    + repeat rewrite Zlength_cons. pose proof (IH test) as Htail. lia.
    + pose proof (IH test) as Htail. rewrite Zlength_cons. lia.
Qed.

Lemma ClassifiedUnknownCount_bound : forall n states,
  0 <= n -> ClassifiedUnknownCount n states <= n.
Proof.
  intros n states Hn.
  unfold ClassifiedUnknownCount.
  pose proof (Zlength_filter_le (Zrange 1 (n + 1))
    (fun index => Znth index states (-1) =? 1)) as Hle.
  rewrite Zlength_Zrange in Hle by lia.
  replace (n + 1 - 1) with n in Hle by lia.
  exact Hle.
Qed.

Lemma ClassifiedUnknownCount_add_flag_bound : forall n states vertex flag,
  1 <= vertex <= n ->
  Zlength states = n + 1 ->
  Znth vertex states (-1) < -1 ->
  0 <= flag <= 1 ->
  ClassifiedUnknownCount n states + flag <= n.
Proof.
  intros n states vertex flag HvertexRange Hlen Hactive HflagBounds.
  destruct (Z.eq_dec flag 0) as [HflagZero | HflagNotZero].
  - subst flag.
    pose proof (ClassifiedUnknownCount_bound n states (ltac:(lia))) as Hbound.
    lia.
  - assert (HflagOne : flag = 1) by lia. subst flag.
    pose proof (ClassifiedUnknownCount_replace_active_one n states vertex
      HvertexRange Hlen Hactive) as Hcount.
    pose proof (ClassifiedUnknownCount_bound n (replace_Znth vertex 1 states)
      (ltac:(lia))) as Hbound.
    rewrite Hcount in Hbound.
    lia.
Qed.


Definition OperandValueF (variableCount : Z) (values : Z -> Z) (operand : Z) : Z :=
  if operand =? 0 then 0
  else if operand =? variableCount + 1 then 1
  else if operand =? - (variableCount + 1) then -1
  else if operand <? 0 then - values (- operand)
  else values operand.

Definition UpdateFunction (values : Z -> Z) (index newValue : Z) : Z -> Z :=
  fun slot => if slot =? index then newValue else values slot.

Definition TokenInDomain (variableCount token : Z) : Prop :=
  -(variableCount + 1) <= token <= variableCount + 1.

Definition TokenReady (variableCount processedIndex token : Z) : Prop :=
  token = 0 \/ token = variableCount + 1 \/ token = -(variableCount + 1) \/
  (1 <= token <= variableCount /\ processedIndex < token) \/
  (1 <= -token <= variableCount /\ processedIndex < -token).

Definition TokenAboveStart (variableCount start token : Z) : Prop :=
  (0 < token -> token < variableCount + 1 -> start <= token) /\
  (token < 0 -> -(variableCount + 1) < token -> start <= -token).

Definition SubstituteFunction (expressions : Z -> Z) (index replacement : Z) : Z -> Z :=
  fun slot =>
    let token := expressions slot in
    if index <? slot then
      if token =? index then replacement
      else if token =? -index then -replacement
      else token
    else token.

Definition ResolveToken (variableCount index token : Z) : Z :=
  if token =? index then variableCount + 1
  else if token =? -index then 0
  else token.

Definition ZeroFunction : Z -> Z := fun _ => 0.

Fixpoint EliminateFunction (variableCount : Z) (remaining : nat) (current : Z)
    (expressions rules : Z -> Z) {struct remaining} : (Z -> Z) * (Z -> Z) :=
  match remaining with
  | O => (expressions, rules)
  | S rest =>
      let replacement := ResolveToken variableCount current (expressions current) in
      EliminateFunction variableCount rest (current + 1)
        (SubstituteFunction expressions current replacement)
        (UpdateFunction rules current replacement)
  end.

Definition SolvedRules (variableCount : Z) (expressions : list Z) : Z -> Z :=
  snd (EliminateFunction variableCount (Z.to_nat variableCount) 1
    (fun index => Znth index expressions 0) ZeroFunction).

Fixpoint BackRangeFunction (variableCount : Z) (remaining : nat) (low : Z)
    (rules values : Z -> Z) {struct remaining} : Z -> Z :=
  match remaining with
  | O => values
  | S rest =>
      let high := low + Z.of_nat rest in
      let updated := UpdateFunction values high (OperandValueF variableCount values (rules high)) in
      BackRangeFunction variableCount rest low rules updated
  end.

Definition CanonicalFunction (variableCount : Z) (expressions : list Z) : Z -> Z :=
  BackRangeFunction variableCount (Z.to_nat variableCount) 1
    (SolvedRules variableCount expressions) ZeroFunction.

Definition ListFromFunction (variableCount : Z) (values : Z -> Z) : list Z :=
  map values (Zrange 0 (variableCount + 1)).

Lemma OperandValueF_list : forall variableCount (values : list Z) token,
  OperandValue variableCount values token =
  OperandValueF variableCount (fun index => Znth index values 0) token.
Proof.
  intros variableCount values token.
  unfold OperandValue, OperandValueF. reflexivity.
Qed.

Lemma OperandValueF_const_zero : forall variableCount values,
  OperandValueF variableCount values 0 = 0.
Proof.
  intros variableCount values. unfold OperandValueF.
  destruct (0 =? 0) eqn:Hzero; [reflexivity | rewrite Z.eqb_neq in Hzero; lia].
Qed.

Lemma OperandValueF_const_pos : forall variableCount values,
  0 < variableCount -> OperandValueF variableCount values (variableCount + 1) = 1.
Proof.
  intros variableCount values Hpositive. unfold OperandValueF.
  destruct (variableCount + 1 =? 0) eqn:Hzero;
    [rewrite Z.eqb_eq in Hzero; lia | rewrite Z.eqb_neq in Hzero].
  destruct (variableCount + 1 =? variableCount + 1) eqn:Hsame;
    [reflexivity | rewrite Z.eqb_neq in Hsame; lia].
Qed.

Lemma OperandValueF_const_neg : forall variableCount values,
  0 < variableCount -> OperandValueF variableCount values (-(variableCount + 1)) = -1.
Proof.
  intros variableCount values Hpositive. unfold OperandValueF.
  destruct (-(variableCount + 1) =? 0) eqn:Hzero;
    [rewrite Z.eqb_eq in Hzero; lia | rewrite Z.eqb_neq in Hzero].
  destruct (-(variableCount + 1) =? variableCount + 1) eqn:HpositiveToken;
    [rewrite Z.eqb_eq in HpositiveToken; lia | rewrite Z.eqb_neq in HpositiveToken].
  destruct (-(variableCount + 1) =? -(variableCount + 1)) eqn:Hsame;
    [reflexivity | rewrite Z.eqb_neq in Hsame; lia].
Qed.

Lemma OperandValueF_pos_var : forall variableCount values token,
  0 < variableCount -> 0 < token -> token <> variableCount + 1 ->
  OperandValueF variableCount values token = values token.
Proof.
  intros variableCount values token Hpositive Htoken HnotConst.
  unfold OperandValueF.
  destruct (token =? 0) eqn:Hzero; [rewrite Z.eqb_eq in Hzero; lia | rewrite Z.eqb_neq in Hzero].
  destruct (token =? variableCount + 1) eqn:Hconst;
    [rewrite Z.eqb_eq in Hconst; contradiction | rewrite Z.eqb_neq in Hconst].
  destruct (token =? -(variableCount + 1)) eqn:HnegativeConst;
    [rewrite Z.eqb_eq in HnegativeConst; lia | rewrite Z.eqb_neq in HnegativeConst].
  destruct (token <? 0) eqn:Hnegative; [rewrite Z.ltb_lt in Hnegative; lia | rewrite Z.ltb_ge in Hnegative].
  reflexivity.
Qed.

Lemma OperandValueF_neg_var : forall variableCount values token,
  0 < variableCount -> token < 0 -> token <> -(variableCount + 1) ->
  OperandValueF variableCount values token = - values (-token).
Proof.
  intros variableCount values token Hpositive Htoken HnotConst.
  unfold OperandValueF.
  destruct (token =? 0) eqn:Hzero; [rewrite Z.eqb_eq in Hzero; lia | rewrite Z.eqb_neq in Hzero].
  destruct (token =? variableCount + 1) eqn:HpositiveToken;
    [rewrite Z.eqb_eq in HpositiveToken; lia | rewrite Z.eqb_neq in HpositiveToken].
  destruct (token =? -(variableCount + 1)) eqn:Hconst;
    [rewrite Z.eqb_eq in Hconst; contradiction | rewrite Z.eqb_neq in Hconst].
  destruct (token <? 0) eqn:Hnegative; [reflexivity | rewrite Z.ltb_ge in Hnegative; lia].
Qed.

Lemma OperandValueF_self : forall variableCount values index,
  1 <= index <= variableCount ->
  OperandValueF variableCount values index = values index.
Proof.
  intros variableCount values index Hrange.
  assert (Hpositive : 0 < variableCount) by lia.
  assert (HindexPositive : 0 < index) by lia.
  assert (HnotConst : index <> variableCount + 1) by lia.
  exact (OperandValueF_pos_var variableCount values index Hpositive HindexPositive HnotConst).
Qed.

Lemma OperandValueF_neg_self : forall variableCount values index,
  1 <= index <= variableCount ->
  OperandValueF variableCount values (-index) = - values index.
Proof.
  intros variableCount values index Hrange.
  assert (Hpositive : 0 < variableCount) by lia.
  assert (Hnegative : -index < 0) by lia.
  assert (HnotConst : -index <> -(variableCount + 1)) by lia.
  rewrite (OperandValueF_neg_var variableCount values (-index) Hpositive Hnegative HnotConst).
  replace (- -index) with index by ring. reflexivity.
Qed.

Lemma OperandValueF_neg_bounded : forall variableCount values token,
  0 < variableCount ->
  TokenInDomain variableCount token ->
  OperandValueF variableCount values (-token) = - OperandValueF variableCount values token.
Proof.
  intros variableCount values token Hpositive Hbounds.
  unfold TokenInDomain in Hbounds.
  destruct (Z.eq_dec token 0) as [Hzero | Hzero].
  - subst token. rewrite OperandValueF_const_zero, OperandValueF_const_zero. ring.
  - destruct (Z.eq_dec token (variableCount + 1)) as [Hpos | Hpos].
    + subst token.
      rewrite OperandValueF_const_neg by lia.
      rewrite OperandValueF_const_pos by lia.
      reflexivity.
    + destruct (Z.eq_dec token (-(variableCount + 1))) as [Hneg | Hneg].
      * subst token.
        replace (- (-(variableCount + 1))) with (variableCount + 1) by ring.
        rewrite OperandValueF_const_pos by lia.
        rewrite OperandValueF_const_neg by lia.
        reflexivity.
      * destruct (Z_lt_ge_dec token 0) as [Hnegative | Hnonnegative].
        -- rewrite (OperandValueF_pos_var variableCount values (-token) Hpositive ltac:(lia)
              ltac:(intro Heq; apply Hpos; lia)).
           rewrite (OperandValueF_neg_var variableCount values token Hpositive Hnegative Hneg).
           ring.
        -- assert (HtokenPositive : 0 < token) by lia.
           rewrite (OperandValueF_neg_var variableCount values (-token) Hpositive ltac:(lia)
             ltac:(intro Heq; apply Hneg; lia)).
           rewrite (OperandValueF_pos_var variableCount values token Hpositive HtokenPositive Hpos).
           replace (- -token) with token by ring. reflexivity.
Qed.

Lemma UpdateFunction_same : forall values index newValue,
  UpdateFunction values index newValue index = newValue.
Proof.
  intros values index newValue. unfold UpdateFunction.
  destruct (index =? index) eqn:Hsame; [reflexivity | rewrite Z.eqb_neq in Hsame; lia].
Qed.

Lemma UpdateFunction_diff : forall values index newValue slot,
  slot <> index -> UpdateFunction values index newValue slot = values slot.
Proof.
  intros values index newValue slot Hdifferent. unfold UpdateFunction.
  destruct (slot =? index) eqn:Hsame;
    [rewrite Z.eqb_eq in Hsame; contradiction | reflexivity].
Qed.

Lemma OperandValueF_update_ready : forall variableCount values updateIndex newValue
    processedIndex token,
  1 <= processedIndex <= variableCount ->
  updateIndex <= processedIndex ->
  TokenReady variableCount processedIndex token ->
  OperandValueF variableCount (UpdateFunction values updateIndex newValue) token =
  OperandValueF variableCount values token.
Proof.
  intros variableCount values updateIndex newValue processedIndex token
    HprocessedRange HupdateLe Hready.
  assert (Hpositive : 0 < variableCount) by lia.
  unfold TokenReady in Hready.
  destruct Hready as [Hzero | [HpositiveConst | [HnegativeConst |
    [HpositiveVar | HnegativeVar]]]].
  - subst token. repeat rewrite OperandValueF_const_zero. reflexivity.
  - subst token. repeat rewrite OperandValueF_const_pos by lia. reflexivity.
  - subst token. repeat rewrite OperandValueF_const_neg by lia. reflexivity.
  - destruct HpositiveVar as [Hrange Hgreater].
    assert (HtokenNotIndex : token <> updateIndex) by lia.
    assert (HtokenNotConst : token <> variableCount + 1) by lia.
    assert (HtokenPositive : 0 < token) by lia.
    rewrite (OperandValueF_pos_var variableCount
      (UpdateFunction values updateIndex newValue) token Hpositive HtokenPositive HtokenNotConst).
    rewrite (OperandValueF_pos_var variableCount values token Hpositive HtokenPositive HtokenNotConst).
    rewrite UpdateFunction_diff by exact HtokenNotIndex. reflexivity.
  - destruct HnegativeVar as [Hrange Hgreater].
    assert (HtokenNotIndex : -token <> updateIndex) by lia.
    assert (HtokenNotConst : token <> -(variableCount + 1)) by lia.
    assert (HtokenNegative : token < 0) by lia.
    rewrite (OperandValueF_neg_var variableCount
      (UpdateFunction values updateIndex newValue) token Hpositive HtokenNegative HtokenNotConst).
    rewrite (OperandValueF_neg_var variableCount values token Hpositive HtokenNegative HtokenNotConst).
    rewrite UpdateFunction_diff by exact HtokenNotIndex. reflexivity.
Qed.

Lemma Znth_Zrange_aux : forall (count : nat) (low index default : Z),
  0 <= index < Z.of_nat count ->
  Znth index (Zrange_aux low count) default = low + index.
Proof.
  induction count as [|count IH]; intros low index default Hrange.
  - simpl in Hrange. lia.
  - destruct (Z.eq_dec index 0) as [Hzero | Hzero].
    + subst index. unfold Znth. simpl. lia.
    + assert (Hpositive : 0 < index) by lia.
      assert (Hnat : Z.to_nat index = S (Z.to_nat (index - 1))).
      { apply Nat2Z.inj.
        rewrite Nat2Z.inj_succ.
        rewrite !Z2Nat.id by lia.
        lia. }
      unfold Znth. simpl. rewrite Hnat. simpl.
      assert (Hrec := IH (low + 1) (index - 1) default).
      unfold Znth in Hrec.
      rewrite Hrec by (simpl in Hrange; lia).
      lia.
Qed.

Lemma Znth_Zrange_from_zero : forall high index default,
  0 <= high -> 0 <= index < high ->
  Znth index (Zrange 0 high) default = index.
Proof.
  intros high index default Hnonnegative Hrange.
  unfold Zrange.
  replace (high - 0) with high by lia.
  pose proof (Znth_Zrange_aux (Z.to_nat high) 0 index default) as Hvalue.
  rewrite Hvalue by (rewrite Z2Nat.id by lia; lia).
  lia.
Qed.

Lemma ListFromFunction_Zlength : forall variableCount values,
  0 <= variableCount ->
  Zlength (ListFromFunction variableCount values) = variableCount + 1.
Proof.
  intros variableCount values Hnonnegative.
  unfold ListFromFunction.
  rewrite Zlength_map.
  rewrite Zlength_Zrange by lia.
  replace (variableCount + 1 - 0) with (variableCount + 1) by lia.
  reflexivity.
Qed.

Lemma ListFromFunction_znth : forall variableCount values index default,
  0 <= variableCount -> 0 <= index < variableCount + 1 ->
  Znth index (ListFromFunction variableCount values) default = values index.
Proof.
  intros variableCount values index default Hnonnegative Hrange.
  unfold ListFromFunction.
  rewrite (Znth_map values (Zrange 0 (variableCount + 1)) index 0 default)
    by (rewrite Zlength_Zrange by lia; lia).
  rewrite Znth_Zrange_from_zero by lia.
  reflexivity.
Qed.


Lemma ResolveToken_spec : forall variableCount current token,
  1 <= current <= variableCount ->
  TokenInDomain variableCount token ->
  TokenAboveStart variableCount current token ->
  TokenInDomain variableCount (ResolveToken variableCount current token) /\
  TokenReady variableCount current (ResolveToken variableCount current token) /\
  TokenAboveStart variableCount (current + 1) (ResolveToken variableCount current token) /\
  (forall values,
    values current = OperandValueF variableCount values (ResolveToken variableCount current token) ->
    OperandValueF variableCount values token =
    OperandValueF variableCount values (ResolveToken variableCount current token)).
Proof.
  intros variableCount current token HcurrentRange Hbounds Habove.
  destruct Habove as [HabovePositive HaboveNegative].
  assert (Hpositive : 0 < variableCount) by lia.
  unfold TokenInDomain in Hbounds.
  unfold ResolveToken.
  destruct (token =? current) eqn:Hself.
  - rewrite Z.eqb_eq in Hself. subst token.
    split; [unfold TokenInDomain; lia |].
    split; [unfold TokenReady; right; left; reflexivity |].
    split; [unfold TokenAboveStart; split; intros; lia |].
    intros values Hvalue.
    rewrite OperandValueF_self by exact HcurrentRange.
    exact Hvalue.
  - rewrite Z.eqb_neq in Hself.
    destruct (token =? -current) eqn:HnegativeSelf.
    + rewrite Z.eqb_eq in HnegativeSelf. subst token.
      split; [unfold TokenInDomain; lia |].
      split; [unfold TokenReady; left; reflexivity |].
      split; [unfold TokenAboveStart; split; intros; lia |].
      intros values Hvalue.
      rewrite OperandValueF_neg_self by exact HcurrentRange.
      rewrite OperandValueF_const_zero in Hvalue.
      rewrite Hvalue. rewrite OperandValueF_const_zero. ring.
    + rewrite Z.eqb_neq in HnegativeSelf.
      destruct (Z.eq_dec token 0) as [Hzero | Hzero].
      * subst token.
        split; [unfold TokenInDomain; lia |].
        split; [unfold TokenReady; left; reflexivity |].
        split; [unfold TokenAboveStart; split; intros; lia |].
        intros values Hvalue. reflexivity.
      * destruct (Z.eq_dec token (variableCount + 1)) as [HpositiveConst | HpositiveConst].
        -- subst token.
           split; [unfold TokenInDomain; lia |].
           split; [unfold TokenReady; right; left; reflexivity |].
           split; [unfold TokenAboveStart; split; intros; lia |].
           intros values Hvalue. reflexivity.
        -- destruct (Z.eq_dec token (-(variableCount + 1))) as [HnegativeConst | HnegativeConst].
           ++ subst token.
              split; [unfold TokenInDomain; lia |].
              split; [unfold TokenReady; right; right; left; reflexivity |].
              split; [unfold TokenAboveStart; split; intros; lia |].
              intros values Hvalue. reflexivity.
           ++ destruct (Z_lt_ge_dec token 0) as [Hnegative | Hnonnegative].
              ** assert (HlowerStrict : -(variableCount + 1) < token) by lia.
                 assert (HtargetLower : current <= -token) by
                   exact (HaboveNegative Hnegative HlowerStrict).
                 assert (HtargetGreater : current < -token) by lia.
                 assert (HtargetBound : 1 <= -token <= variableCount) by lia.
                 split; [unfold TokenInDomain; lia |].
                 split; [unfold TokenReady; right; right; right; right;
                   exact (conj HtargetBound HtargetGreater) |].
                 split; [unfold TokenAboveStart; split; intros; lia |].
                 intros values Hvalue. reflexivity.
              ** assert (HtokenPositive : 0 < token) by lia.
                 assert (HupperStrict : token < variableCount + 1) by lia.
                 assert (HtargetLower : current <= token) by
                   exact (HabovePositive HtokenPositive HupperStrict).
                 assert (HtargetGreater : current < token) by lia.
                 assert (HtargetBound : 1 <= token <= variableCount) by lia.
                 split; [unfold TokenInDomain; lia |].
                 split; [unfold TokenReady; right; right; right; left;
                   exact (conj HtargetBound HtargetGreater) |].
                 split; [unfold TokenAboveStart; split; intros; lia |].
                 intros values Hvalue. reflexivity.
Qed.

Lemma SubstituteFunction_semantics : forall variableCount expressions current replacement values slot,
  1 <= current <= variableCount ->
  current < slot ->
  TokenInDomain variableCount replacement ->
  values current = OperandValueF variableCount values replacement ->
  OperandValueF variableCount values (expressions slot) =
  OperandValueF variableCount values (SubstituteFunction expressions current replacement slot).
Proof.
  intros variableCount expressions current replacement values slot HcurrentRange HcurrentLt
    HreplacementBound HcurrentValue.
  unfold SubstituteFunction.
  destruct (current <? slot) eqn:Htest; [rewrite Z.ltb_lt in Htest | rewrite Z.ltb_nlt in Htest; lia].
  destruct (expressions slot =? current) eqn:HpositiveRef.
  - rewrite Z.eqb_eq in HpositiveRef.
    rewrite HpositiveRef.
    rewrite OperandValueF_self by exact HcurrentRange.
    exact HcurrentValue.
  - rewrite Z.eqb_neq in HpositiveRef.
    destruct (expressions slot =? -current) eqn:HnegativeRef.
    + rewrite Z.eqb_eq in HnegativeRef.
      rewrite HnegativeRef.
      rewrite OperandValueF_neg_self by exact HcurrentRange.
      assert (HvariablePositive : 0 < variableCount) by lia.
      rewrite (OperandValueF_neg_bounded variableCount values replacement HvariablePositive HreplacementBound).
      rewrite <- HcurrentValue. reflexivity.
    + reflexivity.
Qed.

Lemma SubstituteFunction_domain : forall variableCount expressions current replacement slot,
  TokenInDomain variableCount replacement ->
  TokenInDomain variableCount (expressions slot) ->
  TokenInDomain variableCount (SubstituteFunction expressions current replacement slot).
Proof.
  intros variableCount expressions current replacement slot HreplacementBound HoldBound.
  unfold SubstituteFunction, TokenInDomain in *.
  destruct (current <? slot) eqn:Htest.
  - destruct (expressions slot =? current) eqn:HpositiveRef; [exact HreplacementBound |].
    destruct (expressions slot =? -current) eqn:HnegativeRef; [lia | exact HoldBound].
  - exact HoldBound.
Qed.

Lemma TokenReady_neg_next : forall variableCount current replacement,
  1 <= current <= variableCount ->
  TokenReady variableCount current replacement ->
  TokenAboveStart variableCount (current + 1) (-replacement).
Proof.
  intros variableCount current replacement HcurrentRange Hready.
  unfold TokenReady in Hready.
  unfold TokenAboveStart.
  destruct Hready as [Hzero | [HpositiveConst | [HnegativeConst |
    [HpositiveVar | HnegativeVar]]]].
  - subst replacement. split.
    + intros Hpositive Hupper; lia.
    + intros Hnegative Hlower; lia.
  - subst replacement. split.
    + intros Hpositive Hupper; lia.
    + intros Hnegative Hlower; lia.
  - subst replacement. split.
    + intros Hpositive Hupper; lia.
    + intros Hnegative Hlower; lia.
  - destruct HpositiveVar as [Hrange Hgreater]. split.
    + intros Hpositive Hupper; lia.
    + intros Hnegative Hlower; lia.
  - destruct HnegativeVar as [Hrange Hgreater]. split.
    + intros Hpositive Hupper; lia.
    + intros Hnegative Hlower; lia.
Qed.

Lemma SubstituteFunction_above : forall variableCount expressions current replacement slot,
  1 <= current <= variableCount ->
  current < slot ->
  TokenReady variableCount current replacement ->
  TokenAboveStart variableCount (current + 1) replacement ->
  TokenAboveStart variableCount current (expressions slot) ->
  TokenAboveStart variableCount (current + 1)
    (SubstituteFunction expressions current replacement slot).
Proof.
  intros variableCount expressions current replacement slot HcurrentRange HcurrentLt
    HreplacementReady HreplacementAbove HoldAbove.
  unfold SubstituteFunction at 1.
  destruct (current <? slot) eqn:Htest; [rewrite Z.ltb_lt in Htest | rewrite Z.ltb_nlt in Htest; lia].
  destruct (expressions slot =? current) eqn:HpositiveRef.
  - exact HreplacementAbove.
  - rewrite Z.eqb_neq in HpositiveRef.
    destruct (expressions slot =? -current) eqn:HnegativeRef.
    + exact (TokenReady_neg_next variableCount current replacement HcurrentRange HreplacementReady).
    + rewrite Z.eqb_neq in HnegativeRef.
      unfold TokenAboveStart in *.
      split.
      * intros Hpositive Hupper.
        assert (Hlower : current <= expressions slot) by exact (proj1 HoldAbove Hpositive Hupper).
        lia.
      * intros Hnegative Hlower.
        assert (HtargetLower : current <= -(expressions slot)) by exact (proj2 HoldAbove Hnegative Hlower).
        assert (HtargetGreater : current < -(expressions slot)) by lia.
        lia.
Qed.

Definition SatisfiesProcessed (variableCount start : Z) (rules values : Z -> Z) : Prop :=
  forall processedIndex, 1 <= processedIndex /\ processedIndex < start ->
    values processedIndex = OperandValueF variableCount values (rules processedIndex).

Definition EliminationInvariant (variableCount current : Z)
    (original currentExpressions rules : Z -> Z) : Prop :=
  (forall index, current <= index /\ index <= variableCount ->
    TokenInDomain variableCount (currentExpressions index)) /\
  (forall index, current <= index /\ index <= variableCount ->
    TokenAboveStart variableCount current (currentExpressions index)) /\
  (forall processedIndex, 1 <= processedIndex /\ processedIndex < current ->
    TokenReady variableCount processedIndex (rules processedIndex)) /\
  (forall values, SatisfiesProcessed variableCount current rules values ->
    (forall processedIndex, 1 <= processedIndex /\ processedIndex < current ->
      values processedIndex = OperandValueF variableCount values (original processedIndex)) /\
    (forall index, current <= index /\ index <= variableCount ->
      OperandValueF variableCount values (original index) =
      OperandValueF variableCount values (currentExpressions index))).

Lemma EliminationInvariant_initial : forall variableCount (expressions : list Z),
  1 <= variableCount ->
  (forall index, 1 <= index <= variableCount -> TokenInDomain variableCount (Znth index expressions 0)) ->
  EliminationInvariant variableCount 1 (fun index => Znth index expressions 0)
    (fun index => Znth index expressions 0) ZeroFunction.
Proof.
  intros variableCount expressions Hpositive Hbounds.
  unfold EliminationInvariant.
  split.
  - intros index Hrange. destruct Hrange as [HindexLower HindexUpper].
    apply Hbounds. exact (conj HindexLower HindexUpper).
  - split.
    + intros index Hrange. destruct Hrange as [HindexLower HindexUpper].
      pose proof (Hbounds index (conj HindexLower HindexUpper)) as HtokenBound.
      unfold TokenAboveStart, TokenInDomain in *.
      split; intros; lia.
    + split.
      * intros processedIndex Hrange. lia.
      * intros values Hsatisfied. split.
        -- intros processedIndex Hrange. lia.
        -- intros index Hrange. reflexivity.
Qed.

Lemma EliminationStepInvariant : forall variableCount current original currentExpressions rules,
  1 <= current /\ current <= variableCount ->
  EliminationInvariant variableCount current original currentExpressions rules ->
  let replacement := ResolveToken variableCount current (currentExpressions current) in
  EliminationInvariant variableCount (current + 1) original
    (SubstituteFunction currentExpressions current replacement)
    (UpdateFunction rules current replacement).
Proof.
  intros variableCount current original currentExpressions rules HcurrentRange Hinvariant.
  destruct HcurrentRange as [HcurrentLower HcurrentUpper].
  destruct Hinvariant as [Hbound [Habove [Hready Hmain]]].
  set (replacement := ResolveToken variableCount current (currentExpressions current)).
  assert (HcurrentBound : TokenInDomain variableCount (currentExpressions current)).
  { apply Hbound. split; lia. }
  assert (HcurrentAbove : TokenAboveStart variableCount current (currentExpressions current)).
  { apply Habove. split; lia. }
  pose proof (ResolveToken_spec variableCount current (currentExpressions current)
    (conj HcurrentLower HcurrentUpper) HcurrentBound HcurrentAbove) as Hresolve.
  change (TokenInDomain variableCount replacement /\
    TokenReady variableCount current replacement /\
    TokenAboveStart variableCount (current + 1) replacement /\
    (forall values,
      values current = OperandValueF variableCount values replacement ->
      OperandValueF variableCount values (currentExpressions current) =
      OperandValueF variableCount values replacement)) in Hresolve.
  destruct Hresolve as [HreplacementBound [HreplacementReady [HreplacementAbove HresolveSound]]].
  unfold EliminationInvariant.
  split.
  - intros slot Hslot. destruct Hslot as [HslotLower HslotUpper].
    assert (HcurrentLt : current < slot) by lia.
    apply SubstituteFunction_domain.
    + exact HreplacementBound.
    + apply Hbound. split; lia.
  - split.
    + intros slot Hslot. destruct Hslot as [HslotLower HslotUpper].
      assert (HcurrentLt : current < slot) by lia.
      apply SubstituteFunction_above with (slot := slot); try assumption.
      * exact (conj HcurrentLower HcurrentUpper).
      * apply Habove. split; lia.
    + split.
      * intros processedIndex Hprocessed. destruct Hprocessed as [HprocessedLower HprocessedLt].
        destruct (Z.eq_dec processedIndex current) as [Hsame | Hdifferent].
        -- subst processedIndex. rewrite UpdateFunction_same. exact HreplacementReady.
        -- rewrite UpdateFunction_diff by exact Hdifferent.
           apply Hready. split; lia.
      * intros values HnewSatisfied.
        assert (HoldSatisfied : SatisfiesProcessed variableCount current rules values).
        { intros processedIndex Hprocessed.
          destruct Hprocessed as [HprocessedLower HprocessedLt].
          assert (HprocessedNew : 1 <= processedIndex /\ processedIndex < current + 1) by (split; lia).
          pose proof (HnewSatisfied processedIndex HprocessedNew) as Hrule.
          rewrite UpdateFunction_diff in Hrule by lia.
          exact Hrule. }
        assert (HcurrentRule : values current = OperandValueF variableCount values replacement).
        { assert (HcurrentProcessedNew : 1 <= current /\ current < current + 1) by (split; lia).
          pose proof (HnewSatisfied current HcurrentProcessedNew) as Hrule.
          rewrite UpdateFunction_same in Hrule.
          exact Hrule. }
        pose proof (Hmain values HoldSatisfied) as HoldMain.
        destruct HoldMain as [HoldProcessed HoldUnprocessed].
        split.
        { intros processedIndex Hprocessed. destruct Hprocessed as [HprocessedLower HprocessedLt].
          destruct (Z.eq_dec processedIndex current) as [Hsame | Hdifferent].
          { subst processedIndex.
            assert (HrangeCurrent : current <= current /\ current <= variableCount) by (split; lia).
            assert (HequivCurrent := HoldUnprocessed current HrangeCurrent).
            rewrite HcurrentRule.
            rewrite <- (HresolveSound values HcurrentRule).
            symmetry. exact HequivCurrent. }
          { apply HoldProcessed. split; lia. } }
        { intros slot Hslot. destruct Hslot as [HslotLower HslotUpper].
          assert (HcurrentLt : current < slot) by lia.
          assert (HrangeSlotOld : current <= slot /\ slot <= variableCount) by (split; lia).
          assert (HequivSlot := HoldUnprocessed slot HrangeSlotOld).
          assert (Hsubst := SubstituteFunction_semantics variableCount currentExpressions current
            replacement values slot (conj HcurrentLower HcurrentUpper) HcurrentLt HreplacementBound
            HcurrentRule).
          exact (eq_trans HequivSlot Hsubst). }
Qed.

Lemma EliminateFunctionInvariant : forall remaining variableCount current original currentExpressions rules,
  1 <= current ->
  current + Z.of_nat remaining = variableCount + 1 ->
  EliminationInvariant variableCount current original currentExpressions rules ->
  let result := EliminateFunction variableCount remaining current currentExpressions rules in
  EliminationInvariant variableCount (current + Z.of_nat remaining) original (fst result) (snd result).
Proof.
  induction remaining as [|remaining IH]; intros variableCount current original currentExpressions rules
    HcurrentLower Hremaining Hinvariant.
  - simpl. replace (current + 0) with current by lia. exact Hinvariant.
  - assert (HnatSucc : Z.of_nat (S remaining) = Z.of_nat remaining + 1) by
      (rewrite Nat2Z.inj_succ; reflexivity).
    rewrite HnatSucc in Hremaining.
    rewrite HnatSucc.
    replace (current + (Z.of_nat remaining + 1)) with (current + 1 + Z.of_nat remaining) by lia.
    simpl.
    assert (HcurrentUpper : current <= variableCount) by lia.
    assert (Hstep := EliminationStepInvariant variableCount current original currentExpressions rules
      (conj HcurrentLower HcurrentUpper) Hinvariant).
    apply IH.
    + lia.
    + lia.
    + exact Hstep.
Qed.


Definition BackGood (variableCount : Z) (rules values : Z -> Z) (index : Z) : Prop :=
  (-1 <= values index /\ values index <= 1) /\
  values index = OperandValueF variableCount values (rules index).

Lemma OperandValueF_ready_bounded : forall variableCount values processedIndex token,
  0 < variableCount ->
  TokenReady variableCount processedIndex token ->
  (forall target, processedIndex < target /\ target <= variableCount ->
    -1 <= values target /\ values target <= 1) ->
  -1 <= OperandValueF variableCount values token /\ OperandValueF variableCount values token <= 1.
Proof.
  intros variableCount values processedIndex token Hpositive Hready Houtside.
  unfold TokenReady in Hready.
  destruct Hready as [Hzero | [HpositiveConst | [HnegativeConst |
    [HpositiveVar | HnegativeVar]]]].
  - subst token. rewrite OperandValueF_const_zero. split; lia.
  - subst token. rewrite OperandValueF_const_pos by lia. split; lia.
  - subst token. rewrite OperandValueF_const_neg by lia. split; lia.
  - destruct HpositiveVar as [Hrange Hgreater].
    assert (HnotConst : token <> variableCount + 1) by lia.
    assert (HtokenPositive : 0 < token) by lia.
    rewrite (OperandValueF_pos_var variableCount values token Hpositive HtokenPositive HnotConst).
    exact (Houtside token (conj Hgreater (proj2 Hrange))).
  - destruct HnegativeVar as [Hrange Hgreater].
    assert (HnotConst : token <> -(variableCount + 1)) by lia.
    assert (HtokenNegative : token < 0) by lia.
    rewrite (OperandValueF_neg_var variableCount values token Hpositive HtokenNegative HnotConst).
    pose proof (Houtside (-token) (conj Hgreater (proj2 Hrange))) as Htarget.
    destruct Htarget as [HtargetLower HtargetUpper].
    split; lia.
Qed.

Lemma BackRangeFunction_spec : forall remaining variableCount low rules values,
  1 <= low ->
  low + Z.of_nat remaining <= variableCount + 1 ->
  (forall index, low <= index /\ index <= variableCount -> TokenReady variableCount index (rules index)) ->
  (forall index, low + Z.of_nat remaining <= index /\ index <= variableCount ->
    BackGood variableCount rules values index) ->
  forall index, low <= index /\ index <= variableCount ->
    BackGood variableCount rules (BackRangeFunction variableCount remaining low rules values) index.
Proof.
  induction remaining as [|remaining IH]; intros variableCount low rules values Hlow Hremaining Hready Houtside index HindexRange.
  - simpl in Hremaining, Houtside |- *.
    apply Houtside.
    assert (HlowIndex : low + 0 <= index) by lia.
    assert (HindexUpper : index <= variableCount) by lia.
    exact (conj HlowIndex HindexUpper).
  - simpl.
    assert (HnatSucc : Z.of_nat (S remaining) = Z.of_nat remaining + 1) by
      (rewrite Nat2Z.inj_succ; reflexivity).
    rewrite HnatSucc in Hremaining.
    rewrite HnatSucc in Houtside.
    set (high := low + Z.of_nat remaining).
    assert (HnatNonneg : 0 <= Z.of_nat remaining) by lia.
    assert (HhighLower : low <= high) by (unfold high; lia).
    assert (HhighUpper : high <= variableCount) by (unfold high; lia).
    assert (HhighRangeReady : 1 <= high <= variableCount) by (split; lia).
    assert (HreadyHigh : TokenReady variableCount high (rules high)) by
      (apply Hready; exact (conj HhighLower HhighUpper)).
    assert (HoutsideTri : forall target, high < target /\ target <= variableCount ->
        -1 <= values target /\ values target <= 1).
    { intros target HtargetRange. destruct HtargetRange as [HtargetGreater HtargetUpper].
      assert (HoutsideRange : low + (Z.of_nat remaining + 1) <= target /\ target <= variableCount) by
        (unfold high in HtargetGreater; split; lia).
      exact (proj1 (Houtside target HoutsideRange)). }
    assert (HoutsideUpdated : forall index0, high <= index0 /\ index0 <= variableCount ->
        BackGood variableCount rules
          (UpdateFunction values high (OperandValueF variableCount values (rules high))) index0).
    { intros index0 Hindex0Range. destruct Hindex0Range as [Hindex0Lower Hindex0Upper].
      destruct (Z.eq_dec index0 high) as [Hsame | Hdifferent].
      - subst index0.
        unfold BackGood.
        assert (HvalueBound := OperandValueF_ready_bounded variableCount values high (rules high)
          (ltac:(lia)) HreadyHigh HoutsideTri).
        split.
        + rewrite UpdateFunction_same. exact HvalueBound.
        + rewrite UpdateFunction_same.
          assert (HovfEq := OperandValueF_update_ready variableCount values high
            (OperandValueF variableCount values (rules high)) high (rules high)
            HhighRangeReady (ltac:(lia)) HreadyHigh).
          rewrite HovfEq. reflexivity.
      - assert (Hindex0Greater : high < index0) by lia.
        assert (HoutsideRange : low + (Z.of_nat remaining + 1) <= index0 /\ index0 <= variableCount) by
          (unfold high in Hindex0Greater; split; lia).
        assert (HoriginalGood := Houtside index0 HoutsideRange).
        assert (Hindex0Ready : TokenReady variableCount index0 (rules index0)) by
          (apply Hready; split; lia).
        assert (Hindex0RangeReady : 1 <= index0 <= variableCount) by (split; lia).
        assert (HovfEq := OperandValueF_update_ready variableCount values high
          (OperandValueF variableCount values (rules high)) index0 (rules index0)
          Hindex0RangeReady (ltac:(lia)) Hindex0Ready).
        unfold BackGood in HoriginalGood.
        unfold BackGood.
        split.
        + rewrite UpdateFunction_diff by exact Hdifferent.
          exact (proj1 HoriginalGood).
        + rewrite UpdateFunction_diff by exact Hdifferent.
          rewrite (proj2 HoriginalGood).
          rewrite HovfEq.
          reflexivity. }
    apply (IH variableCount low rules
      (UpdateFunction values high (OperandValueF variableCount values (rules high)))
      Hlow).
    + unfold high in HhighUpper. lia.
    + exact Hready.
    + exact HoutsideUpdated.
    + exact HindexRange.
Qed.

Lemma OperandValueF_congruent : forall variableCount values1 values2 token,
  0 < variableCount ->
  TokenInDomain variableCount token ->
  (forall index, 1 <= index <= variableCount -> values1 index = values2 index) ->
  OperandValueF variableCount values1 token = OperandValueF variableCount values2 token.
Proof.
  intros variableCount values1 values2 token Hpositive Hbounds Hagree.
  unfold TokenInDomain in Hbounds.
  destruct (Z.eq_dec token 0) as [Hzero | Hzero].
  - subst token. repeat rewrite OperandValueF_const_zero. reflexivity.
  - destruct (Z.eq_dec token (variableCount + 1)) as [HpositiveConst | HpositiveConst].
    + subst token. repeat rewrite OperandValueF_const_pos by lia. reflexivity.
    + destruct (Z.eq_dec token (-(variableCount + 1))) as [HnegativeConst | HnegativeConst].
      * subst token. repeat rewrite OperandValueF_const_neg by lia. reflexivity.
      * destruct (Z_lt_ge_dec token 0) as [Hnegative | Hnonnegative].
        -- assert (HtargetRange : 1 <= -token <= variableCount) by lia.
           rewrite (OperandValueF_neg_var variableCount values1 token Hpositive Hnegative HnegativeConst).
           rewrite (OperandValueF_neg_var variableCount values2 token Hpositive Hnegative HnegativeConst).
           rewrite (Hagree (-token) HtargetRange). reflexivity.
        -- assert (HtokenPositive : 0 < token) by lia.
           assert (HtargetRange : 1 <= token <= variableCount) by lia.
           rewrite (OperandValueF_pos_var variableCount values1 token Hpositive HtokenPositive HpositiveConst).
           rewrite (OperandValueF_pos_var variableCount values2 token Hpositive HtokenPositive HpositiveConst).
           rewrite (Hagree token HtargetRange). reflexivity.
Qed.

Lemma CanonicalFunction_correct : forall variableCount (expressions : list Z),
  1 <= variableCount ->
  (forall index, 1 <= index <= variableCount -> TokenInDomain variableCount (Znth index expressions 0)) ->
  let valuesF := CanonicalFunction variableCount expressions in
  (forall index, 1 <= index <= variableCount -> -1 <= valuesF index /\ valuesF index <= 1) /\
  (forall index, 1 <= index <= variableCount ->
    valuesF index = OperandValueF variableCount valuesF (Znth index expressions 0)).
Proof.
  intros variableCount expressions Hpositive Hbounds.
  set (original := fun index => Znth index expressions 0).
  unfold CanonicalFunction, SolvedRules.
  fold original.
  assert (Hnat : Z.of_nat (Z.to_nat variableCount) = variableCount) by
    (apply Z2Nat.id; lia).
  assert (Hremaining : 1 + Z.of_nat (Z.to_nat variableCount) = variableCount + 1) by
    (rewrite Hnat; lia).
  assert (Hinitial : EliminationInvariant variableCount 1 original original ZeroFunction).
  { unfold original.
    exact (EliminationInvariant_initial variableCount expressions Hpositive Hbounds). }
  destruct (EliminateFunction variableCount (Z.to_nat variableCount) 1 original ZeroFunction)
    as [finalExpressions finalRules] eqn:Heliminated.
  pose proof (EliminateFunctionInvariant (Z.to_nat variableCount) variableCount 1 original original
    ZeroFunction (ltac:(lia)) Hremaining Hinitial) as HfinalInvariant.
  rewrite Heliminated in HfinalInvariant.
  cbn [fst snd] in HfinalInvariant.
  rewrite Hremaining in HfinalInvariant.
  destruct HfinalInvariant as [HfinalBound [HfinalAbove [HfinalReady HfinalMain]]].
  assert (HbackOutside : forall index,
      1 + Z.of_nat (Z.to_nat variableCount) <= index /\ index <= variableCount ->
      BackGood variableCount finalRules ZeroFunction index).
  { intros index Hrange. destruct Hrange as [Hlower Hupper].
    rewrite Hnat in Hlower.
    lia. }
  assert (HreadyAll : forall index, 1 <= index /\ index <= variableCount ->
      TokenReady variableCount index (finalRules index)).
  { intros index Hrange. destruct Hrange as [Hlower Hupper].
    apply HfinalReady. split; [exact Hlower | lia]. }
  assert (Hback := BackRangeFunction_spec (Z.to_nat variableCount) variableCount 1 finalRules
    ZeroFunction (ltac:(lia)) (ltac:(rewrite Hnat; lia)) HreadyAll HbackOutside).
  split.
  - intros index Hrange. destruct Hrange as [Hlower Hupper].
    assert (Hgood := Hback index (conj Hlower Hupper)).
    unfold BackGood in Hgood.
    exact (proj1 Hgood).
  - intros index Hrange. destruct Hrange as [Hlower Hupper].
    assert (Hsatisfied : SatisfiesProcessed variableCount (variableCount + 1) finalRules
        (BackRangeFunction variableCount (Z.to_nat variableCount) 1 finalRules ZeroFunction)).
    { intros processedIndex Hprocessed. destruct Hprocessed as [HprocessedLower HprocessedLt].
      assert (Hrange : 1 <= processedIndex /\ processedIndex <= variableCount) by (split; lia).
      assert (Hgood := Hback processedIndex Hrange).
      unfold BackGood in Hgood.
      exact (proj2 Hgood). }
    pose proof (HfinalMain
      (BackRangeFunction variableCount (Z.to_nat variableCount) 1 finalRules ZeroFunction)
      Hsatisfied) as HmainResult.
    destruct HmainResult as [HfixedProcessed Hunprocessed].
    assert (HprocessedRange : 1 <= index /\ index < variableCount + 1) by (split; lia).
    assert (Hfixed := HfixedProcessed index HprocessedRange).
    unfold original in Hfixed.
    exact Hfixed.
Qed.

Lemma CanonicalValues_fixed : forall variableCount (expressions : list Z),
  1 <= variableCount ->
  (forall index, 1 <= index <= variableCount -> TokenInDomain variableCount (Znth index expressions 0)) ->
  ExpressionFixedPoint variableCount expressions
    (ListFromFunction variableCount (CanonicalFunction variableCount expressions)).
Proof.
  intros variableCount expressions Hpositive Hbounds.
  set (valuesF := CanonicalFunction variableCount expressions).
  set (valuesList := ListFromFunction variableCount valuesF).
  pose proof (CanonicalFunction_correct variableCount expressions Hpositive Hbounds) as Hcorrect.
  fold valuesF in Hcorrect.
  destruct Hcorrect as [Hthree Hfixed].
  unfold ExpressionFixedPoint.
  split.
  - split.
    + unfold valuesList. apply ListFromFunction_Zlength. lia.
    + intros index Hrange.
      unfold valuesList.
      rewrite ListFromFunction_znth by (destruct Hrange; lia).
      destruct Hrange as [Hlower Hupper].
      exact (Hthree index (conj Hlower Hupper)).
  - intros index Hrange.
    destruct Hrange as [Hlower Hupper].
    unfold valuesList.
    rewrite ListFromFunction_znth by lia.
    pose proof (Hfixed index (conj Hlower Hupper)) as Hvalue.
    assert (HtokenBound : TokenInDomain variableCount (Znth index expressions 0)) by
      (apply Hbounds; exact (conj Hlower Hupper)).
    rewrite OperandValueF_list.
    assert (Hcongruent :
      OperandValueF variableCount
        (fun position => Znth position (ListFromFunction variableCount valuesF) 0)
        (Znth index expressions 0) =
      OperandValueF variableCount valuesF (Znth index expressions 0)).
    { apply (OperandValueF_congruent variableCount
        (fun position => Znth position (ListFromFunction variableCount valuesF) 0) valuesF
        (Znth index expressions 0) (ltac:(lia)) HtokenBound).
      intros position Hposition.
      rewrite ListFromFunction_znth by (destruct Hposition; lia).
      reflexivity. }
    rewrite Hcongruent.
    exact Hvalue.
Qed.


Lemma RepresentsAssignments_expression_fixedpoint :
  forall variableCount initial statements destinations operands expressions,
  ThreeValued variableCount initial ->
  RepresentsAssignments variableCount statements destinations operands expressions ->
  RunAssignments variableCount destinations operands statements initial = initial ->
  ExpressionFixedPoint variableCount expressions initial.
Proof.
  intros variableCount initial statements destinations operands expressions
    Hthree Hrepresents Hfixed.
  unfold ExpressionFixedPoint.
  split.
  - exact Hthree.
  - intros index Hrange.
    pose proof (Hrepresents initial Hthree index Hrange) as Hstep.
    rewrite Hfixed in Hstep.
    exact (eq_sym Hstep).
Qed.



Lemma list_eq_by_nth_appended : forall {A : Type} (values1 values2 : list A) (default : A),
  length values1 = length values2 ->
  (forall position, (position < length values1)%nat -> nth position values1 default = nth position values2 default) ->
  values1 = values2.
Proof.
  induction values1 as [|head1 tail1 IH]; intros values2 default Hlength Hnth.
  - destruct values2 as [|head2 tail2]; simpl in Hlength; [reflexivity | lia].
  - destruct values2 as [|head2 tail2]; simpl in Hlength; [lia |].
    assert (Hhead : head1 = head2).
    { specialize (Hnth 0%nat). simpl in Hnth. apply Hnth. simpl; lia. }
    assert (HtailLength : length tail1 = length tail2) by lia.
    assert (Htail : tail1 = tail2).
    { apply IH with (values2 := tail2) (default := default).
      - exact HtailLength.
      - intros position Hposition.
        specialize (Hnth (S position)).
        simpl in Hnth.
        apply Hnth.
        simpl; lia. }
    subst head2; subst tail2; reflexivity.
Qed.







Lemma RunAssignments_znth_zero_nat : forall k variableCount destinations operands initial,
  0 < Zlength initial ->
  (forall step, 0 <= step < Z.of_nat k -> 1 <= Znth step destinations 0 < Zlength initial) ->
  Znth 0 (RunAssignments variableCount destinations operands (Z.of_nat k) initial) 0 = Znth 0 initial 0.
Proof.
  induction k as [|k IH]; intros variableCount destinations operands initial Hnonempty Hdestinations.
  - replace (Z.of_nat 0) with 0 by lia.
    rewrite RunAssignments_zero. reflexivity.
  - replace (Z.of_nat (S k)) with (Z.of_nat k + 1) by lia.
    rewrite RunAssignments_step by lia.
    set (current := RunAssignments variableCount destinations operands (Z.of_nat k) initial).
    assert (HcurrentLength : Zlength current = Zlength initial).
    { unfold current. rewrite RunAssignments_Zlength by lia. reflexivity. }
    assert (HzeroRange : 0 <= 0 < Zlength current) by lia.
    assert (HstepRange : 0 <= Z.of_nat k < Z.of_nat (S k)).
    { rewrite Nat2Z.inj_succ; lia. }
    assert (HdestinationInitial := Hdestinations (Z.of_nat k) HstepRange).
    assert (HdestinationRange : 0 <= Znth (Z.of_nat k) destinations 0 < Zlength current) by
      (rewrite HcurrentLength; lia).
    destruct (Z.eq_dec (Znth (Z.of_nat k) destinations 0) 0) as [HdestinationZero | HdestinationNonzero].
    + exfalso; lia.
    + rewrite (Znth_replace_Znth_Diff 0 current (Znth (Z.of_nat k) destinations 0) 0
        (OperandValue variableCount current (Znth (Z.of_nat k) operands 0))
        HdestinationRange HzeroRange HdestinationNonzero).
      fold current.
      apply (IH variableCount destinations operands initial Hnonempty).
      intros step Hstep.
      apply Hdestinations.
      assert (Z.of_nat (S k) = Z.of_nat k + 1) by (rewrite Nat2Z.inj_succ; lia).
      lia.
Qed.

Lemma RunAssignments_znth_zero : forall variableCount destinations operands through initial,
  0 < Zlength initial ->
  0 <= through ->
  (forall step, 0 <= step < through -> 1 <= Znth step destinations 0 < Zlength initial) ->
  Znth 0 (RunAssignments variableCount destinations operands through initial) 0 = Znth 0 initial 0.
Proof.
  intros variableCount destinations operands through initial Hnonempty Hthrough Hdestinations.
  pose proof (RunAssignments_znth_zero_nat (Z.to_nat through) variableCount destinations operands initial Hnonempty) as H.
  rewrite Z2Nat.id in H by lia.
  apply H.
  intros step Hstep.
  apply Hdestinations.
  assert (Z.of_nat (Z.to_nat through) = through) by (rewrite Z2Nat.id by lia; reflexivity).
  lia.
Qed.

Lemma ExpressionFixedPoint_run :
  forall variableCount statements destinations operands expressions initial,
  1 <= variableCount ->
  0 <= statements ->
  (forall step, 0 <= step < statements -> 1 <= Znth step destinations 0 <= variableCount) ->
  RepresentsAssignments variableCount statements destinations operands expressions ->
  ExpressionFixedPoint variableCount expressions initial ->
  RunAssignments variableCount destinations operands statements initial = initial.
Proof.
  intros variableCount statements destinations operands expressions initial
    Hpositive Hstatements Hdestinations Hrepresents Hfixed.
  destruct Hfixed as [Hthree Hpoint].
  set (updated := RunAssignments variableCount destinations operands statements initial).
  assert (HlengthInitial : Zlength initial = variableCount + 1) by exact (proj1 Hthree).
  assert (HlengthUpdated : Zlength updated = variableCount + 1).
  { unfold updated.
    rewrite RunAssignments_Zlength by lia.
    exact HlengthInitial. }
  assert (HlengthNat : length updated = length initial).
  { rewrite Zlength_correct in HlengthUpdated, HlengthInitial; lia. }
  apply list_eq_by_nth_appended with (default := 0).
  - exact HlengthNat.
  - intros position Hposition.
    destruct (Z.of_nat position =? 0) eqn:HpositionZero.
    + apply Z.eqb_eq in HpositionZero.
      assert (position = 0)%nat by lia.
      subst position.
      unfold updated.
      apply RunAssignments_znth_zero.
      * lia.
      * exact Hstatements.
      * intros step Hstep.
        destruct (Hdestinations step Hstep) as [HstepLower HstepUpper].
        rewrite HlengthInitial.
        lia.
    + apply Z.eqb_neq in HpositionZero.
      assert (HpositionOne : 1 <= Z.of_nat position) by lia.
      destruct (Z.of_nat position <=? variableCount) eqn:HpositionUpper.
      * apply Z.leb_le in HpositionUpper.
        assert (Hrep := Hrepresents initial Hthree (Z.of_nat position)
          (conj HpositionOne HpositionUpper)).
        assert (HpointIndex := Hpoint (Z.of_nat position)
          (conj HpositionOne HpositionUpper)).
        assert (Hznth : Znth (Z.of_nat position) updated 0 =
          Znth (Z.of_nat position) initial 0).
        { unfold updated.
          rewrite <- Hrep.
          exact (eq_sym HpointIndex). }
        unfold Znth in Hznth.
        destruct (Z.of_nat position <? 0) eqn:HpositionNegative in Hznth.
        { apply Z.ltb_lt in HpositionNegative; lia. }
        { rewrite Nat2Z.id in Hznth. exact Hznth. }
      * apply Z.leb_gt in HpositionUpper.
        rewrite nth_overflow.
        { rewrite nth_overflow. reflexivity.
          rewrite Zlength_correct in HlengthInitial; lia. }
        { rewrite Zlength_correct in HlengthUpdated; lia. }
Qed.


Lemma BackRangeFunction_above : forall remaining variableCount low rules values index,
  low + Z.of_nat remaining <= index ->
  BackRangeFunction variableCount remaining low rules values index = values index.
Proof.
  induction remaining as [|remaining IH]; intros variableCount low rules values index Hbelow.
  - simpl. reflexivity.
  - assert (HnatSucc : Z.of_nat (S remaining) = Z.of_nat remaining + 1) by
      (rewrite Nat2Z.inj_succ; reflexivity).
    rewrite HnatSucc in Hbelow.
    simpl.
    assert (Hrec : low + Z.of_nat remaining <= index) by lia.
    assert (Hdifferent : index <> low + Z.of_nat remaining) by lia.
    rewrite (IH variableCount low rules
      (UpdateFunction values (low + Z.of_nat remaining)
        (OperandValueF variableCount values (rules (low + Z.of_nat remaining)))) index Hrec).
    rewrite UpdateFunction_diff by exact Hdifferent.
    reflexivity.
Qed.

Definition BackPrefixGood (variableCount stop : Z) (rules values : Z -> Z) (index : Z) : Prop :=
  (-1 <= values index /\ values index <= 1) /\
  (index < stop ->
    values index = OperandValueF variableCount values (rules index)).

Lemma BackPrefixFunction_spec : forall remaining variableCount low stop rules values,
  1 <= low ->
  low + Z.of_nat remaining <= stop ->
  stop <= variableCount + 1 ->
  (forall index, low <= index /\ index < stop ->
    TokenReady variableCount index (rules index)) ->
  (forall index, low + Z.of_nat remaining <= index /\ index <= variableCount ->
    BackPrefixGood variableCount stop rules values index) ->
  forall index, low <= index /\ index <= variableCount ->
    BackPrefixGood variableCount stop rules
      (BackRangeFunction variableCount remaining low rules values) index.
Proof.
  induction remaining as [|remaining IH]; intros variableCount low stop rules values Hlow
    Hremaining HstopUpper Hready Houtside index HindexRange.
  - simpl.
    apply Houtside.
    assert (Hlower : low + 0 <= index) by lia.
    assert (Hupper : index <= variableCount) by lia.
    exact (conj Hlower Hupper).
  - assert (HnatSucc : Z.of_nat (S remaining) = Z.of_nat remaining + 1) by
      (rewrite Nat2Z.inj_succ; reflexivity).
    rewrite HnatSucc in Hremaining.
    rewrite HnatSucc in Houtside.
    set (high := low + Z.of_nat remaining).
    assert (HnatNonneg : 0 <= Z.of_nat remaining) by lia.
    assert (HhighLower : low <= high) by (unfold high; lia).
    assert (HhighLtStop : high < stop) by (unfold high; lia).
    assert (HhighUpper : high <= variableCount) by (unfold high; lia).
    assert (HhighRangeReady : 1 <= high <= variableCount) by (split; lia).
    assert (HreadyHigh : TokenReady variableCount high (rules high)) by
      (apply Hready; split; [exact HhighLower | exact HhighLtStop]).
    assert (HoutsideBounds : forall target, high < target /\ target <= variableCount ->
        -1 <= values target /\ values target <= 1).
    { intros target HtargetRange. destruct HtargetRange as [Hgreater Hupper].
      assert (Hrange : low + (Z.of_nat remaining + 1) <= target /\ target <= variableCount) by
        (unfold high in Hgreater; split; lia).
      exact (proj1 (Houtside target Hrange)). }
    assert (HoutsideUpdated : forall index0, high <= index0 /\ index0 <= variableCount ->
        BackPrefixGood variableCount stop rules
          (UpdateFunction values high (OperandValueF variableCount values (rules high))) index0).
    { intros index0 Hindex0Range. destruct Hindex0Range as [Hindex0Lower Hindex0Upper].
      unfold BackPrefixGood.
      destruct (Z.eq_dec index0 high) as [Hsame | Hdifferent].
      - subst index0.
        split.
        + rewrite UpdateFunction_same.
          exact (OperandValueF_ready_bounded variableCount values high (rules high)
            (ltac:(lia)) HreadyHigh HoutsideBounds).
        + intro HltStop.
          rewrite UpdateFunction_same.
          assert (HovfEq := OperandValueF_update_ready variableCount values high
            (OperandValueF variableCount values (rules high)) high (rules high)
            HhighRangeReady (ltac:(lia)) HreadyHigh).
          rewrite HovfEq. reflexivity.
      - assert (Hindex0Greater : high < index0) by lia.
        assert (HoutsideRange : low + (Z.of_nat remaining + 1) <= index0 /\ index0 <= variableCount) by
          (unfold high in Hindex0Greater; split; lia).
        assert (Horiginal := Houtside index0 HoutsideRange).
        split.
        + rewrite UpdateFunction_diff by exact Hdifferent.
          exact (proj1 Horiginal).
        + intro HltStop.
          assert (Hindex0Ready : TokenReady variableCount index0 (rules index0)) by
            (apply Hready; split; [lia | exact HltStop]).
          assert (Hindex0RangeReady : 1 <= index0 <= variableCount) by (split; lia).
          assert (HovfEq := OperandValueF_update_ready variableCount values high
            (OperandValueF variableCount values (rules high)) index0 (rules index0)
            Hindex0RangeReady (ltac:(lia)) Hindex0Ready).
          unfold BackPrefixGood in Horiginal.
          rewrite UpdateFunction_diff by exact Hdifferent.
          rewrite (proj2 Horiginal HltStop).
          rewrite HovfEq.
          reflexivity. }
    simpl.
    apply (IH variableCount low stop rules
      (UpdateFunction values high (OperandValueF variableCount values (rules high))) Hlow).
    + unfold high in HhighLtStop. lia.
    + exact HstopUpper.
    + exact Hready.
    + exact HoutsideUpdated.
    + exact HindexRange.
Qed.


Lemma ZInterval_max_index_aux : forall count low (value : Z -> Z),
  exists index,
    low <= index /\
    index < low + Z.of_nat (S count) /\
    (forall position, low <= position /\ position < low + Z.of_nat (S count) ->
      value position <= value index).
Proof.
  induction count as [|count IH]; intros low value.
  - exists low.
    split; [lia |].
    split; [simpl; lia |].
    intros position Hrange.
    assert (Hposition : position = low) by lia.
    subst position.
    lia.
  - destruct (IH low value) as [old [HoldLow [HoldHigh HoldMax]]].
    set (last := low + Z.of_nat (S count)).
    assert (HlastLow : low <= last) by
      (unfold last; assert (HnatNonneg : 0 <= Z.of_nat (S count)) by lia; lia).
    assert (HlastHigh : last < low + Z.of_nat (S (S count))) by
      (unfold last; rewrite Nat2Z.inj_succ; lia).
    destruct (Z_lt_ge_dec (value last) (value old)) as [HltNew | HgeNew].
    + exists old.
      split; [exact HoldLow |].
      split; [unfold last in HlastHigh; lia |].
      intros position Hrange. destruct Hrange as [Hlow Hhigh].
      destruct (Z_lt_ge_dec position last) as [HltLast | HgeLast].
      * assert (HoldRange : low <= position /\ position < low + Z.of_nat (S count)) by
          (unfold last in HltLast; split; lia).
        exact (HoldMax position HoldRange).
      * assert (Hposition : position = last) by
          (unfold last in *; rewrite Nat2Z.inj_succ in Hhigh; lia).
        subst position.
        lia.
    + exists last.
      split; [exact HlastLow |].
      split; [exact HlastHigh |].
      intros position Hrange. destruct Hrange as [Hlow Hhigh].
      destruct (Z_lt_ge_dec position last) as [HltLast | HgeLast].
      * assert (HoldRange : low <= position /\ position < low + Z.of_nat (S count)) by
          (unfold last in HltLast; split; lia).
        pose proof (HoldMax position HoldRange) as HoldLe.
        lia.
      * assert (Hposition : position = last) by
          (unfold last in *; rewrite Nat2Z.inj_succ in Hhigh; lia).
        subst position.
        lia.
Qed.

Lemma ZInterval_max_index : forall low high (value : Z -> Z),
  low < high ->
  exists index,
    low <= index /\
    index < high /\
    (forall position, low <= position /\ position < high -> value position <= value index).
Proof.
  intros low high value Hinterval.
  set (count := Z.to_nat (high - low - 1)).
  assert (Hcount : Z.of_nat count = high - low - 1) by
    (unfold count; apply Z2Nat.id; lia).
  destruct (ZInterval_max_index_aux count low value) as [index [HindexLow [HindexHigh Hmax]]].
  exists index.
  assert (Hend : low + Z.of_nat (S count) = high) by
    (rewrite Nat2Z.inj_succ, Hcount; lia).
  rewrite Hend in HindexHigh, Hmax.
  repeat split; try assumption.
Qed.


Lemma EliminateFunction_rules_before : forall remaining variableCount current
    expressions rules index,
  index < current ->
  snd (EliminateFunction variableCount remaining current expressions rules) index = rules index.
Proof.
  induction remaining as [|remaining IH]; intros variableCount current expressions rules index Hbelow.
  - simpl. reflexivity.
  - simpl.
    set (replacement := ResolveToken variableCount current (expressions current)).
    assert (HbelowSucc : index < current + 1) by lia.
    pose proof (IH variableCount (current + 1)
      (SubstituteFunction expressions current replacement)
      (UpdateFunction rules current replacement) index HbelowSucc) as Hrec.
    rewrite Hrec.
    rewrite UpdateFunction_diff by (intro Hsame; subst index; lia).
    reflexivity.
Qed.

Lemma EliminateFunction_rule_current : forall remaining variableCount current
    expressions rules,
  snd (EliminateFunction variableCount (S remaining) current expressions rules) current =
    ResolveToken variableCount current (expressions current).
Proof.
  intros remaining variableCount current expressions rules.
  simpl.
  set (replacement := ResolveToken variableCount current (expressions current)).
  pose proof (EliminateFunction_rules_before remaining variableCount (current + 1)
    (SubstituteFunction expressions current replacement)
    (UpdateFunction rules current replacement) current (ltac:(lia))) as Hrec.
  rewrite Hrec.
  rewrite UpdateFunction_same.
  reflexivity.
Qed.

Lemma EliminateFunction_split : forall first second variableCount current expressions rules,
  EliminateFunction variableCount (first + second) current expressions rules =
  match EliminateFunction variableCount first current expressions rules with
  | (partialExpressions, partialRules) =>
      EliminateFunction variableCount second (current + Z.of_nat first)
        partialExpressions partialRules
  end.
Proof.
  induction first as [|first IH]; intros second variableCount current expressions rules.
  - simpl.
    replace (current + 0) with current by lia.
    reflexivity.
  - simpl.
    set (replacement := ResolveToken variableCount current (expressions current)).
    destruct (EliminateFunction variableCount first (current + 1)
      (SubstituteFunction expressions current replacement)
      (UpdateFunction rules current replacement)) as [partialExpressions partialRules] eqn:Hpartial.
    pose proof (IH second variableCount (current + 1)
      (SubstituteFunction expressions current replacement)
      (UpdateFunction rules current replacement)) as Hih.
    rewrite Hpartial in Hih.
    rewrite Hih.
    assert (HnatPos : Z.pos (Pos.of_succ_nat first) = Z.of_nat first + 1) by
      (change (Z.of_nat (S first) = Z.of_nat first + 1);
       rewrite Nat2Z.inj_succ; reflexivity).
    assert (Hcurrent : current + Z.pos (Pos.of_succ_nat first) =
        current + 1 + Z.of_nat first) by
      (rewrite HnatPos; lia).
    rewrite Hcurrent.
    reflexivity.
Qed.


Lemma CurrentDependencyWalk_valueF_to_later : forall n start vertex depth parity
    expressions states path values index stop,
  CurrentDependencyWalk n start vertex depth parity expressions states path ->
  0 <= depth ->
  0 <= index ->
  index < stop ->
  stop < depth ->
  (forall slot, index <= slot /\ slot < stop ->
    values (Znth slot path 0) =
      OperandValueF n values (Znth (Znth slot path 0) expressions 0)) ->
  values (Znth index path 0) =
    PathSign (NegationsAlong expressions path index)
      (NegationsAlong expressions path stop) * values (Znth stop path 0).
Proof.
  intros n start vertex depth parity expressions states path values index stop Hwalk Hdepth
    HindexLower HindexStop HstopDepth Hlocal.
  destruct Hwalk as [_ [_ [_ [_ [Hslots _]]]]].
  set (offset := Z.to_nat (stop - 1 - index)).
  assert (HoffsetEq : Z.of_nat offset = stop - 1 - index) by
    (unfold offset; apply Z2Nat.id; lia).
  assert (Hgeneral : forall step at_index,
    (step <= offset)%nat ->
    at_index = stop - 1 - Z.of_nat step ->
    index <= at_index ->
    0 <= at_index ->
    at_index < stop ->
    values (Znth at_index path 0) =
      PathSign (NegationsAlong expressions path at_index)
        (NegationsAlong expressions path stop) * values (Znth stop path 0)).
  { intros step. induction step as [|step IH].
    - intros at_index Hstep HatEq HatGeIndex HatLower HatLtStop.
      replace at_index with (stop - 1) in * by lia.
      assert (HprevRange : 0 <= stop - 1 < depth) by lia.
      pose proof (Hslots (stop - 1) HprevRange) as Hslot.
      destruct Hslot as [HnodeRange [_ Hnext]].
      assert (HstopRange : 0 <= stop < depth) by lia.
      pose proof (Hslots stop HstopRange) as HstopSlot.
      destruct HstopSlot as [HnextRange _].
      assert (HnextLt : stop - 1 + 1 <? depth = true) by
        (apply Z.ltb_lt; lia).
      rewrite HnextLt in Hnext.
      replace (stop - 1 + 1) with stop in Hnext by lia.
      assert (HexprVar : Znth (Znth (stop - 1) path 0) expressions 0 =
          if Znth (Znth (stop - 1) path 0) expressions 0 <? 0
          then - Znth stop path 0 else Znth stop path 0).
      { destruct (Z_lt_ge_dec (Znth (Znth (stop - 1) path 0) expressions 0) 0)
          as [Hneg | Hnonneg].
        - assert (Htest : Znth (Znth (stop - 1) path 0) expressions 0 <? 0 = true) by
            (apply Z.ltb_lt; exact Hneg).
          rewrite Htest.
          assert (Habs : Z.abs (Znth (Znth (stop - 1) path 0) expressions 0) =
              - Znth (Znth (stop - 1) path 0) expressions 0) by
            (apply Z.abs_neq; lia).
          rewrite Habs in Hnext.
          rewrite <- Hnext.
          ring.
        - assert (Htest : Znth (Znth (stop - 1) path 0) expressions 0 <? 0 = false) by
            (apply Z.ltb_ge; lia).
          rewrite Htest.
          assert (Habs : Z.abs (Znth (Znth (stop - 1) path 0) expressions 0) =
              Znth (Znth (stop - 1) path 0) expressions 0) by
            (apply Z.abs_eq; lia).
          rewrite Habs in Hnext.
          exact Hnext. }
      assert (HlocalAt : values (Znth (stop - 1) path 0) =
          OperandValueF n values (Znth (Znth (stop - 1) path 0) expressions 0)).
      { apply Hlocal. split; [lia | lia]. }
      rewrite HlocalAt.
      rewrite HexprVar.
      pose proof (NegationsAlong_bounds expressions path (stop - 1)) as HprefBounds.
      pose proof (NegationsAlong_bounds expressions path stop) as HstopBounds.
      pose proof (NegationsAlong_succ expressions path (stop - 1) (ltac:(lia))) as Hsucc.
      replace (stop - 1 + 1) with stop in Hsucc by lia.
      destruct (Znth (Znth (stop - 1) path 0) expressions 0 <? 0) eqn:HnegTest.
      + assert (HnotConst : Znth (Znth (stop - 1) path 0) expressions 0 <> -(n + 1)) by
          (intro Hbad; rewrite Hbad in Hnext;
           assert (HabsConst : Z.abs (-(n + 1)) = - (-(n + 1))) by (apply Z.abs_neq; lia);
           rewrite HabsConst in Hnext; pose proof HnextRange; lia).
        assert (HtokenNegative : Znth (Znth (stop - 1) path 0) expressions 0 < 0) by
          (apply Z.ltb_lt; exact HnegTest).
        rewrite (OperandValueF_neg_var n values (- Znth stop path 0)
          (ltac:(pose proof HnextRange; lia)) (ltac:(pose proof HnextRange; lia))
          (ltac:(pose proof HnextRange; lia))).
        assert (Hdiff := mod2_add1_ne (NegationsAlong expressions path (stop - 1))
          (NegationsAlong expressions path stop) HprefBounds HstopBounds Hsucc).
        unfold PathSign.
        destruct (Z.eqb (NegationsAlong expressions path (stop - 1))
          (NegationsAlong expressions path stop)) eqn:Heq.
        * rewrite Z.eqb_eq in Heq.
          exfalso; apply Hdiff; symmetry; exact Heq.
        * replace (- (- Znth stop path 0)) with (Znth stop path 0) by ring.
          ring.
      + assert (HnotConst : Znth (Znth (stop - 1) path 0) expressions 0 <> n + 1) by
          (intro Hbad; rewrite Hbad in Hnext;
           assert (HabsConst : Z.abs (n + 1) = n + 1) by (apply Z.abs_eq; lia);
           rewrite HabsConst in Hnext; pose proof HnextRange; lia).
        assert (HtokenPositive : 0 < Znth (Znth (stop - 1) path 0) expressions 0) by
          (apply Z.ltb_ge in HnegTest;
           assert (HtokenNonzero : Znth (Znth (stop - 1) path 0) expressions 0 <> 0) by
             (intro HzeroToken; rewrite HzeroToken in Hnext; simpl in Hnext;
              pose proof HnextRange; lia);
           lia).
        rewrite (OperandValueF_pos_var n values (Znth stop path 0)
          (ltac:(pose proof HnextRange; lia)) (ltac:(pose proof HnextRange; lia))
          (ltac:(pose proof HnextRange; lia))).
        assert (Hsame := mod2_add0_eq (NegationsAlong expressions path (stop - 1))
          (NegationsAlong expressions path stop) HprefBounds HstopBounds Hsucc).
        unfold PathSign.
        destruct (Z.eqb (NegationsAlong expressions path (stop - 1))
          (NegationsAlong expressions path stop)) eqn:Heq.
        * ring.
        * rewrite Z.eqb_neq in Heq.
          exfalso; apply Heq; symmetry; exact Hsame.
    - intros at_index Hstep HatEq HatGeIndex HatLower HatLtStop.
      assert (HatLtPrev : at_index < stop - 1) by
        (rewrite HatEq; assert (Hzpos : 0 < Z.of_nat (S step)) by
          (rewrite Nat2Z.inj_succ; assert (Hnat : 0 <= Z.of_nat step) by lia; lia); lia).
      assert (HprevIndex : 0 <= at_index + 1 < depth) by lia.
      assert (HprevLtStop : at_index + 1 < stop) by lia.
      assert (HprevGeIndex : index <= at_index + 1) by lia.
      assert (HprevEq : at_index + 1 = stop - 1 - Z.of_nat step) by
        (rewrite HatEq; rewrite Nat2Z.inj_succ; lia).
      assert (HstepLe : (step <= offset)%nat) by lia.
      assert (Hrec := IH (at_index + 1) HstepLe HprevEq HprevGeIndex
        (ltac:(lia)) HprevLtStop).
      assert (HatPathRange : 0 <= at_index < depth) by lia.
      pose proof (Hslots at_index HatPathRange) as Hslot.
      destruct Hslot as [HnodeRange [_ Hnext]].
      assert (HnextLt : at_index + 1 <? depth = true) by (apply Z.ltb_lt; lia).
      rewrite HnextLt in Hnext.
      pose proof (Hslots (at_index + 1) HprevIndex) as HnextSlot.
      destruct HnextSlot as [HnextRange _].
      assert (HexprVar : Znth (Znth at_index path 0) expressions 0 =
          if Znth (Znth at_index path 0) expressions 0 <? 0
          then - Znth (at_index + 1) path 0 else Znth (at_index + 1) path 0).
      { destruct (Z_lt_ge_dec (Znth (Znth at_index path 0) expressions 0) 0)
          as [Hneg | Hnonneg].
        - assert (Htest : Znth (Znth at_index path 0) expressions 0 <? 0 = true) by
            (apply Z.ltb_lt; exact Hneg).
          rewrite Htest.
          assert (Habs : Z.abs (Znth (Znth at_index path 0) expressions 0) =
              - Znth (Znth at_index path 0) expressions 0) by
            (apply Z.abs_neq; lia).
          rewrite Habs in Hnext.
          rewrite <- Hnext.
          ring.
        - assert (Htest : Znth (Znth at_index path 0) expressions 0 <? 0 = false) by
            (apply Z.ltb_ge; lia).
          rewrite Htest.
          assert (Habs : Z.abs (Znth (Znth at_index path 0) expressions 0) =
              Znth (Znth at_index path 0) expressions 0) by
            (apply Z.abs_eq; lia).
          rewrite Habs in Hnext.
          exact Hnext. }
      assert (HlocalAt : values (Znth at_index path 0) =
          OperandValueF n values (Znth (Znth at_index path 0) expressions 0)).
      { apply Hlocal. split; [exact HatGeIndex | exact HatLtStop]. }
      rewrite HlocalAt.
      rewrite HexprVar.
      pose proof (NegationsAlong_bounds expressions path at_index) as HatBounds.
      pose proof (NegationsAlong_bounds expressions path (at_index + 1)) as HnextBounds.
      pose proof (NegationsAlong_bounds expressions path stop) as HstopBounds.
      pose proof (NegationsAlong_succ expressions path at_index HatLower) as Hsucc.
      destruct (Znth (Znth at_index path 0) expressions 0 <? 0) eqn:HnegTest.
      + assert (HnotConst : Znth (Znth at_index path 0) expressions 0 <> -(n + 1)) by
          (intro Hbad; rewrite Hbad in Hnext;
           assert (HabsConst : Z.abs (-(n + 1)) = - (-(n + 1))) by (apply Z.abs_neq; lia);
           rewrite HabsConst in Hnext; pose proof HnextRange; lia).
        assert (HtokenNegative : Znth (Znth at_index path 0) expressions 0 < 0) by
          (apply Z.ltb_lt; exact HnegTest).
        rewrite (OperandValueF_neg_var n values (- Znth (at_index + 1) path 0)
          (ltac:(pose proof HnextRange; lia)) (ltac:(pose proof HnextRange; lia))
          (ltac:(pose proof HnextRange; lia))).
        replace (- (- Znth (at_index + 1) path 0)) with (Znth (at_index + 1) path 0) by ring.
        rewrite Hrec.
        assert (Hdiff := mod2_add1_ne (NegationsAlong expressions path at_index)
          (NegationsAlong expressions path (at_index + 1)) HatBounds HnextBounds Hsucc).
        assert (HsignStep : PathSign (NegationsAlong expressions path at_index)
            (NegationsAlong expressions path (at_index + 1)) = -1).
        { unfold PathSign.
          destruct (Z.eqb (NegationsAlong expressions path at_index)
            (NegationsAlong expressions path (at_index + 1))) eqn:Heq.
          - rewrite Z.eqb_eq in Heq.
          exfalso; apply Hdiff; symmetry; exact Heq.
          - reflexivity. }
        pose proof (PathSign_mul (NegationsAlong expressions path at_index)
          (NegationsAlong expressions path (at_index + 1))
          (NegationsAlong expressions path stop) HatBounds HnextBounds HstopBounds) as Hmul.
        rewrite HsignStep in Hmul.
        replace (-1 *
          PathSign (NegationsAlong expressions path (at_index + 1))
            (NegationsAlong expressions path stop)) with
          (-
          PathSign (NegationsAlong expressions path (at_index + 1))
            (NegationsAlong expressions path stop)) in Hmul by ring.
        replace (PathSign (NegationsAlong expressions path at_index)
          (NegationsAlong expressions path stop)) with
          (- PathSign (NegationsAlong expressions path (at_index + 1))
            (NegationsAlong expressions path stop)) by exact Hmul.
        ring.
      + assert (HnotConst : Znth (Znth at_index path 0) expressions 0 <> n + 1) by
          (intro Hbad; rewrite Hbad in Hnext;
           assert (HabsConst : Z.abs (n + 1) = n + 1) by (apply Z.abs_eq; lia);
           rewrite HabsConst in Hnext; pose proof HnextRange; lia).
        assert (HtokenPositive : 0 < Znth (Znth at_index path 0) expressions 0) by
          (apply Z.ltb_ge in HnegTest;
           assert (HtokenNonzero : Znth (Znth at_index path 0) expressions 0 <> 0) by
             (intro HzeroToken; rewrite HzeroToken in Hnext; simpl in Hnext;
              pose proof HnextRange; lia);
           lia).
        rewrite (OperandValueF_pos_var n values (Znth (at_index + 1) path 0)
          (ltac:(pose proof HnextRange; lia)) (ltac:(pose proof HnextRange; lia))
          (ltac:(pose proof HnextRange; lia))).
        rewrite Hrec.
        assert (Hsame := mod2_add0_eq (NegationsAlong expressions path at_index)
          (NegationsAlong expressions path (at_index + 1)) HatBounds HnextBounds Hsucc).
        assert (HsignStep : PathSign (NegationsAlong expressions path at_index)
            (NegationsAlong expressions path (at_index + 1)) = 1).
        { unfold PathSign.
          destruct (Z.eqb (NegationsAlong expressions path at_index)
            (NegationsAlong expressions path (at_index + 1))) eqn:Heq.
          - reflexivity.
          - rewrite Z.eqb_neq in Heq.
          exfalso; apply Heq; symmetry; exact Hsame. }
        pose proof (PathSign_mul (NegationsAlong expressions path at_index)
          (NegationsAlong expressions path (at_index + 1))
          (NegationsAlong expressions path stop) HatBounds HnextBounds HstopBounds) as Hmul.
        rewrite HsignStep in Hmul.
        replace (1 *
          PathSign (NegationsAlong expressions path (at_index + 1))
            (NegationsAlong expressions path stop)) with
          (PathSign (NegationsAlong expressions path (at_index + 1))
            (NegationsAlong expressions path stop)) in Hmul by ring.
        replace (PathSign (NegationsAlong expressions path at_index)
          (NegationsAlong expressions path stop)) with
          (PathSign (NegationsAlong expressions path (at_index + 1))
            (NegationsAlong expressions path stop)) by exact Hmul.
        ring. }
  assert (HstepOffset : (offset <= offset)%nat) by lia.
  assert (HatIndexEq : index = stop - 1 - Z.of_nat offset) by (rewrite HoffsetEq; lia).
  assert (HindexLe : index <= index) by lia.
  specialize (Hgeneral offset index HstepOffset HatIndexEq HindexLe HindexLower HindexStop).
  exact Hgeneral.
Qed.


Lemma BackRangeFunction_rule_const_pos : forall remaining variableCount low rules values index,
  0 < variableCount ->
  low <= index /\ index < low + Z.of_nat remaining ->
  rules index = variableCount + 1 ->
  BackRangeFunction variableCount remaining low rules values index = 1.
Proof.
  induction remaining as [|remaining IH]; intros variableCount low rules values index Hpositive
    Hrange Hrule.
  - simpl in Hrange. lia.
  - assert (HnatSucc : Z.of_nat (S remaining) = Z.of_nat remaining + 1) by
      (rewrite Nat2Z.inj_succ; reflexivity).
    rewrite HnatSucc in Hrange.
    set (high := low + Z.of_nat remaining).
    destruct (Z.eq_dec index high) as [Hsame | Hdifferent].
    + subst index.
      change (BackRangeFunction variableCount remaining low rules
        (UpdateFunction values high (OperandValueF variableCount values (rules high))) high = 1).
      rewrite (BackRangeFunction_above remaining variableCount low rules
        (UpdateFunction values high (OperandValueF variableCount values (rules high))) high) by
        (unfold high; lia).
      rewrite UpdateFunction_same.
      rewrite Hrule.
      rewrite OperandValueF_const_pos by lia.
      reflexivity.
    + assert (HindexLtHigh : index < high) by (unfold high in *; lia).
      change (BackRangeFunction variableCount remaining low rules
        (UpdateFunction values high (OperandValueF variableCount values (rules high))) index = 1).
      apply (IH variableCount low rules
        (UpdateFunction values high (OperandValueF variableCount values (rules high))) index
        Hpositive).
      * split; [lia | unfold high in HindexLtHigh; lia].
      * exact Hrule.
Qed.


Lemma PathSign_self : forall prefix, PathSign prefix prefix = 1.
Proof.
  intros prefix.
  unfold PathSign.
  destruct (Z.eqb prefix prefix) eqn:Heq.
  - reflexivity.
  - rewrite Z.eqb_neq in Heq. exfalso. exact (Heq eq_refl).
Qed.

Lemma PathSign_neg_mul_eq : forall prefix next total,
  0 <= prefix <= 1 -> 0 <= next <= 1 -> 0 <= total <= 1 ->
  next <> prefix ->
  - PathSign next total = PathSign prefix total.
Proof.
  intros prefix next total Hprefix Hnext Htotal Hdifferent.
  assert (Hsign : PathSign prefix next = -1).
  { unfold PathSign.
    destruct (Z.eqb prefix next) eqn:Heq.
    - rewrite Z.eqb_eq in Heq. exfalso. apply Hdifferent. symmetry. exact Heq.
    - reflexivity. }
  pose proof (PathSign_mul prefix next total Hprefix Hnext Htotal) as Hmul.
  rewrite Hsign in Hmul.
  replace (-1 * PathSign next total) with (- PathSign next total) in Hmul by ring.
  exact Hmul.
Qed.

Lemma PathSign_pos_mul_eq : forall prefix next total,
  0 <= prefix <= 1 -> 0 <= next <= 1 -> 0 <= total <= 1 ->
  next = prefix ->
  PathSign next total = PathSign prefix total.
Proof.
  intros prefix next total Hprefix Hnext Htotal Hsame.
  subst next.
  reflexivity.
Qed.


Definition NormalizeValues (values : list Z) : list Z :=
  match values with
  | [] => []
  | _ :: tail => 0 :: tail
  end.

Lemma NormalizeValues_length : forall values,
  length (NormalizeValues values) = length values.
Proof.
  intros values. destruct values as [|head tail]; reflexivity.
Qed.

Lemma NormalizeValues_Zlength : forall values,
  Zlength (NormalizeValues values) = Zlength values.
Proof.
  intros values. destruct values as [|head tail]; reflexivity.
Qed.

Lemma NormalizeValues_zero : forall values,
  values <> [] ->
  Znth 0 (NormalizeValues values) 0 = 0.
Proof.
  intros values Hnonempty. destruct values as [|head tail]; [contradiction | reflexivity].
Qed.

Lemma NormalizeValues_positive : forall values index,
  1 <= index ->
  Znth index (NormalizeValues values) 0 = Znth index values 0.
Proof.
  intros values index Hindex.
  destruct values as [|head tail]; [reflexivity |].
  simpl.
  assert (Hnat : exists position, Z.to_nat index = S position).
  { assert (Hznat : Z.of_nat (Z.to_nat index) = index) by (apply Z2Nat.id; lia).
    destruct (Z.to_nat index) as [|position] eqn:Hcase.
    - simpl in Hznat. lia.
    - exists position. reflexivity. }
  destruct Hnat as [position Hposition].
  unfold Znth.
  destruct (index <? 0) eqn:Hnegative; [apply Z.ltb_lt in Hnegative; lia |].
  rewrite Hposition. simpl. reflexivity.
Qed.

Lemma OperandValue_congruent : forall n values1 values2 token,
  0 < n ->
  TokenInDomain n token ->
  (forall index, 1 <= index <= n -> Znth index values1 0 = Znth index values2 0) ->
  OperandValue n values1 token = OperandValue n values2 token.
Proof.
  intros n values1 values2 token Hpositive Hbounds Hagree.
  rewrite OperandValueF_list.
  rewrite (OperandValueF_congruent n (fun index => Znth index values1 0)
    (fun index => Znth index values2 0) token Hpositive Hbounds).
  - rewrite <- OperandValueF_list. reflexivity.
  - intros index Hindex. apply Hagree. exact Hindex.
Qed.

Lemma ExpressionFixedPoint_normalize : forall n expressions values,
  0 < n ->
  (forall index, 1 <= index <= n -> TokenInDomain n (Znth index expressions 0)) ->
  ExpressionFixedPoint n expressions values ->
  ExpressionFixedPoint n expressions (NormalizeValues values) /\
  forall index, 1 <= index <= n ->
    Znth index (NormalizeValues values) 0 = Znth index values 0.
Proof.
  intros n expressions values Hpositive Hbounds Hfixed.
  destruct Hfixed as [Hthree Hfacts].
  assert (Hnonempty : values <> []).
  { intro Hempty. subst values. destruct Hthree as [Hlength _]. unfold Zlength in Hlength. simpl in Hlength. lia. }
  split.
  - unfold ExpressionFixedPoint. split.
    + unfold ThreeValued. split.
      * rewrite NormalizeValues_Zlength. exact (proj1 Hthree).
      * intros index Hindex.
        rewrite NormalizeValues_positive by lia.
        exact ((proj2 Hthree) index Hindex).
    + intros index Hindex.
      rewrite NormalizeValues_positive by lia.
      specialize (Hfacts index Hindex).
      rewrite Hfacts.
      apply OperandValue_congruent.
      * exact Hpositive.
      * apply Hbounds. exact Hindex.
      * intros position Hposition.
        symmetry. apply NormalizeValues_positive. exact (proj1 Hposition).
  - intros index Hindex. apply NormalizeValues_positive. exact (proj1 Hindex).
Qed.

Lemma Zofnat_nonneg_local : forall size : nat, 0 <= Z.of_nat size.
Proof.
  induction size as [|size IH].
  - simpl. lia.
  - pose proof (Nat2Z.inj_succ size) as Hsucc. lia.
Qed.

Lemma Znth_zero_cons_local : forall {A : Type} (head : A) (tail : list A) (default : A),
  Znth 0 (head :: tail) default = head.
Proof.
  intros A head tail default.
  unfold Znth.
  destruct (0 <? 0) eqn:Hnegative; [apply Z.ltb_lt in Hnegative; lia |].
  simpl. reflexivity.
Qed.

Lemma Znth_cons_succ_local : forall {A : Type} (head : A) (tail : list A) (index : Z) (default : A),
  0 <= index ->
  Znth (index + 1) (head :: tail) default = Znth index tail default.
Proof.
  intros A head tail index default Hnonnegative.
  assert (Hnat : Z.to_nat (index + 1) = S (Z.to_nat index)).
  { apply Nat2Z.inj.
    assert (Hzn : Z.of_nat (Z.to_nat index) = index) by (apply Z2Nat.id; lia).
    assert (Hzsucc : Z.of_nat (Z.to_nat (index + 1)) = index + 1) by
      (apply Z2Nat.id; lia).
    pose proof (Nat2Z.inj_succ (Z.to_nat index)) as Hsucc.
    lia. }
  unfold Znth.
  destruct (index + 1 <? 0) eqn:HsuccNegative; [apply Z.ltb_lt in HsuccNegative; lia |].
  destruct (index <? 0) eqn:HindexNegative; [apply Z.ltb_lt in HindexNegative; lia |].
  rewrite Hnat. simpl. reflexivity.
Qed.

Fixpoint AllTernaryLists (size : nat) : list (list Z) :=
  match size with
  | O => [[]]
  | S rest =>
      flat_map (fun tail =>
        [-1 :: tail; 0 :: tail; 1 :: tail]) (AllTernaryLists rest)
  end.

Lemma Zlength_cons_Z : forall {A : Type} (head : A) (tail : list A),
  Zlength (head :: tail) = Zlength tail + 1.
Proof.
  intros A head tail.
  rewrite (Zlength_correct (head :: tail)).
  rewrite (Zlength_correct tail).
  change (Z.of_nat (S (length tail)) = Z.of_nat (length tail) + 1).
  pose proof (Nat2Z.inj_succ (length tail)) as Hsucc. lia.
Qed.

Lemma In_flat_map_intro : forall {A B : Type} (items : list A)
    (expand : A -> list B) (source : A) (target : B),
  In source items ->
  In target (expand source) ->
  In target (flat_map expand items).
Proof.
  induction items as [|head tail IH]; intros expand source target Hsource Htarget.
  - contradiction.
  - destruct Hsource as [Hsame | Hsource].
    + subst source. simpl. apply in_or_app. left. exact Htarget.
    + simpl. apply in_or_app. right. exact (IH expand source target Hsource Htarget).
Qed.

Lemma AllTernaryLists_length : forall size values,
  In values (AllTernaryLists size) -> Zlength values = Z.of_nat size.
Proof.
  induction size as [|size IH]; intros values Hmembership.
  - simpl in Hmembership. destruct Hmembership as [Hempty | Hfalse]; [subst; reflexivity | contradiction].
  - simpl in Hmembership.
    apply in_flat_map in Hmembership.
    destruct Hmembership as [tail [Htail Hcandidates]].
    assert (HtailLength := IH tail Htail).
    destruct Hcandidates as [Hcandidate | Hrest].
    + subst values. rewrite Zlength_cons_Z, HtailLength. pose proof (Nat2Z.inj_succ size) as Hsucc. lia.
    + destruct Hrest as [Hcandidate | Hrest].
      * subst values. rewrite Zlength_cons_Z, HtailLength. pose proof (Nat2Z.inj_succ size) as Hsucc. lia.
      * destruct Hrest as [Hcandidate | Hfalse].
        -- subst values. rewrite Zlength_cons_Z, HtailLength. pose proof (Nat2Z.inj_succ size) as Hsucc. lia.
        -- contradiction.
Qed.

Lemma AllTernaryLists_values : forall size values index,
  In values (AllTernaryLists size) ->
  0 <= index < Z.of_nat size ->
  -1 <= Znth index values 0 <= 1.
Proof.
  induction size as [|size IH]; intros values index Hmembership Hrange.
  - lia.
  - simpl in Hmembership.
    apply in_flat_map in Hmembership.
    destruct Hmembership as [tail [Htail Hcandidates]].
    destruct Hcandidates as [Hcandidate | Hrest].
    + subst values.
      destruct (Z.eq_dec index 0) as [Hzero | Hnonzero].
      * subst. rewrite Znth_zero_cons_local. split; lia.
      * assert (Hprev : 0 <= index - 1 < Z.of_nat size) by
          (pose proof (Nat2Z.inj_succ size) as Hsucc; lia).
        specialize (IH tail (index - 1) Htail Hprev).
        replace index with (index - 1 + 1) by ring.
        rewrite Znth_cons_succ_local by lia. exact IH.
    + destruct Hrest as [Hcandidate | Hrest].
      * subst values.
        destruct (Z.eq_dec index 0) as [Hzero | Hnonzero].
        -- subst. rewrite Znth_zero_cons_local. split; lia.
        -- assert (Hprev : 0 <= index - 1 < Z.of_nat size) by
            (pose proof (Nat2Z.inj_succ size) as Hsucc; lia).
           specialize (IH tail (index - 1) Htail Hprev).
           replace index with (index - 1 + 1) by ring.
           rewrite Znth_cons_succ_local by lia. exact IH.
      * destruct Hrest as [Hcandidate | Hfalse].
        -- subst values.
           destruct (Z.eq_dec index 0) as [Hzero | Hnonzero].
           ++ subst. rewrite Znth_zero_cons_local. split; lia.
           ++ assert (Hprev : 0 <= index - 1 < Z.of_nat size) by
               (pose proof (Nat2Z.inj_succ size) as Hsucc; lia).
              specialize (IH tail (index - 1) Htail Hprev).
              replace index with (index - 1 + 1) by ring.
              rewrite Znth_cons_succ_local by lia. exact IH.
        -- contradiction.
Qed.

Lemma AllTernaryLists_complete : forall size values,
  Zlength values = Z.of_nat size ->
  (forall index, 0 <= index < Z.of_nat size -> -1 <= Znth index values 0 <= 1) ->
  In values (AllTernaryLists size).
Proof.
  induction size as [|size IH]; intros values Hsize Hbounds.
  - destruct values as [|head tail].
    + simpl. left. reflexivity.
    + rewrite Zlength_cons_Z in Hsize.
      pose proof (Zlength_nonneg tail). lia.
  - destruct values as [|head tail].
    + unfold Zlength in Hsize. simpl in Hsize.
      pose proof (Zofnat_nonneg_local size). lia.
    + simpl.
      assert (HheadBounds : -1 <= head <= 1).
      { specialize (Hbounds 0). rewrite Znth_zero_cons_local in Hbounds. apply Hbounds.
        split; [lia | pose proof (Nat2Z.inj_succ size) as Hsucc; lia]. }
      assert (HtailLength : Zlength tail = Z.of_nat size).
      { rewrite Zlength_cons_Z in Hsize. pose proof (Nat2Z.inj_succ size) as Hsucc. lia. }
      assert (HtailBounds : forall index, 0 <= index < Z.of_nat size ->
        -1 <= Znth index tail 0 <= 1).
      { intros index Hindex.
        assert (HindexSucc : 0 <= index + 1 < Z.of_nat (S size)).
        { pose proof (Nat2Z.inj_succ size) as Hsucc. lia. }
        specialize (Hbounds (index + 1) HindexSucc).
        rewrite Znth_cons_succ_local in Hbounds by lia.
        exact Hbounds. }
      assert (HtailIn := IH tail HtailLength HtailBounds).
      apply (In_flat_map_intro (AllTernaryLists size)
        (fun tail => [-1 :: tail; 0 :: tail; 1 :: tail]) tail (head :: tail) HtailIn).
      assert (HheadCases : head = -1 \/ head = 0 \/ head = 1) by lia.
      destruct HheadCases as [Hhead | HheadCases].
      * left. congruence.
      * destruct HheadCases as [Hhead | Hhead].
        -- right; left. congruence.
        -- right; right; left. congruence.
Qed.

Lemma NegBool_true_local : forall flag : bool,
  negb flag = true <-> flag = false.
Proof.
  intros flag. destruct flag; simpl; split; intro H; try discriminate; reflexivity.
Qed.

Lemma AndBool_true_local : forall flag1 flag2 : bool,
  andb flag1 flag2 = true <-> flag1 = true /\ flag2 = true.
Proof.
  intros flag1 flag2. destruct flag1; destruct flag2; simpl; split; intro H; try discriminate; try intuition.
Qed.

Lemma forallb_true_iff : forall {A : Type} (items : list A) (test : A -> bool)
    (property : A -> Prop),
  (forall item, test item = true <-> property item) ->
  forallb test items = true <->
  forall item, In item items -> property item.
Proof.
  induction items as [|head tail IH]; intros test property Htest.
  - simpl. split; [intros _ item Hin; contradiction | reflexivity].
  - simpl. split.
    + intro Hboth. apply AndBool_true_local in Hboth. destruct Hboth as [Hhead Htail].
      intros item Hmember. destruct Hmember as [Hsame | Hmember].
      * subst item. apply (proj1 (Htest head)). exact Hhead.
      * apply (proj1 (IH test property Htest) Htail item Hmember).
    + intro Hall. apply AndBool_true_local. split.
      * apply (proj2 (Htest head)). apply Hall. left. reflexivity.
      * apply (proj2 (IH test property Htest)). intros item Hmember.
        apply Hall. right. exact Hmember.
Qed.

Definition ExpressionFixedPointB (n : Z) (expressions values : list Z) : bool :=
  andb
    (andb (Zlength values =? n + 1)
      (forallb (fun index =>
        andb (-1 <=? Znth index values 0) (Znth index values 0 <=? 1))
        (Zrange 1 (n + 1))))
    (forallb (fun index =>
      (Znth index values 0 =? OperandValue n values (Znth index expressions 0)))
      (Zrange 1 (n + 1))).

Lemma ThreeValuedBoundB_true : forall value,
  andb (-1 <=? value) (value <=? 1) = true <-> -1 <= value <= 1.
Proof.
  intros value. repeat rewrite AndBool_true_local.
  split.
  - intros [Hlow Hhigh]; split; apply Z.leb_le; assumption.
  - intros [Hlow Hhigh]; split; apply Z.leb_le; assumption.
Qed.

Lemma ExpressionFixedPointB_true : forall n expressions values,
  0 <= n ->
  ExpressionFixedPointB n expressions values = true <->
  ExpressionFixedPoint n expressions values.
Proof.
  intros n expressions values Hnonnegative.
  unfold ExpressionFixedPointB, ExpressionFixedPoint, ThreeValued.
  repeat rewrite AndBool_true_local.
  set (range := Zrange 1 (n + 1)).
  split.
  - intros [[Hlength HboundsBool] HequationsBool].
    assert (HboundsAll : forall item, In item range -> -1 <= Znth item values 0 <= 1).
    { apply (proj1 (forallb_true_iff range
          (fun index => andb (-1 <=? Znth index values 0) (Znth index values 0 <=? 1))
          (fun index => -1 <= Znth index values 0 <= 1)
          (fun item => ThreeValuedBoundB_true (Znth item values 0))) HboundsBool). }
    assert (HequationsAll : forall item, In item range ->
        Znth item values 0 = OperandValue n values (Znth item expressions 0)).
    { apply (proj1 (forallb_true_iff range
          (fun index => (Znth index values 0 =? OperandValue n values (Znth index expressions 0)))
          (fun index => Znth index values 0 = OperandValue n values (Znth index expressions 0))
          (fun item => Z.eqb_eq (Znth item values 0)
            (OperandValue n values (Znth item expressions 0)))) HequationsBool). }
    split.
    + split.
      * apply Z.eqb_eq in Hlength. exact Hlength.
      * intros index Hrange. apply HboundsAll. apply In_Zrange. lia.
    + intros index Hrange. apply HequationsAll. apply In_Zrange. lia.
  - intros [[Hlength Hbounds] Hequations].
    assert (HboundsBool : forallb
        (fun index => andb (-1 <=? Znth index values 0) (Znth index values 0 <=? 1)) range = true).
    { apply (proj2 (forallb_true_iff range
          (fun index => andb (-1 <=? Znth index values 0) (Znth index values 0 <=? 1))
          (fun index => -1 <= Znth index values 0 <= 1)
          (fun item => ThreeValuedBoundB_true (Znth item values 0)))).
      intros index HinRange. apply In_Zrange in HinRange. apply Hbounds. lia. }
    assert (HequationsBool : forallb
        (fun index => (Znth index values 0 =? OperandValue n values (Znth index expressions 0))) range = true).
    { apply (proj2 (forallb_true_iff range
          (fun index => (Znth index values 0 =? OperandValue n values (Znth index expressions 0)))
          (fun index => Znth index values 0 = OperandValue n values (Znth index expressions 0))
          (fun item => Z.eqb_eq (Znth item values 0)
            (OperandValue n values (Znth item expressions 0))))).
      intros index HinRange. apply In_Zrange in HinRange. apply Hequations. lia. }
    repeat split.
    + apply Z.eqb_eq. exact Hlength.
    + exact HboundsBool.
    + exact HequationsBool.
Qed.

Definition NonforcedWitnessB (n : Z) (expressions : list Z) (index : Z)
    (values : list Z) : bool :=
  andb
    (andb (ExpressionFixedPointB n expressions values)
      (negb (Znth index values 0 =? 0)))
    (Znth 0 values 0 =? 0).

Lemma NonforcedWitnessB_true : forall n expressions index values,
  0 <= n ->
  NonforcedWitnessB n expressions index values = true <->
  ExpressionFixedPoint n expressions values /\
  Znth index values 0 <> 0 /\ Znth 0 values 0 = 0.
Proof.
  intros n expressions index values Hnonnegative.
  unfold NonforcedWitnessB.
  repeat rewrite AndBool_true_local.
  pose proof (ExpressionFixedPointB_true n expressions values Hnonnegative) as Hfp.
  split.
  - intros [[HfpBool HnonzeroBool] HzeroBool].
    split.
    + apply (proj1 Hfp). exact HfpBool.
    + split.
      * apply NegBool_true_local in HnonzeroBool. rewrite Z.eqb_neq in HnonzeroBool. exact HnonzeroBool.
      * apply Z.eqb_eq in HzeroBool. exact HzeroBool.
  - intros [Hfixed [Hnonzero Hzero]].
    split.
    + split.
      * apply (proj2 Hfp). exact Hfixed.
      * apply NegBool_true_local. apply Z.eqb_neq. exact Hnonzero.
    + apply Z.eqb_eq. exact Hzero.
Qed.

Lemma find_some_property : forall {A : Type} (test : A -> bool) (items : list A) (value : A),
  find test items = Some value -> In value items /\ test value = true.
Proof.
  intros A test items. induction items as [|head tail IH]; intros value Hfind.
  - simpl in Hfind. discriminate.
  - simpl in Hfind. destruct (test head) eqn:Hhead.
    + injection Hfind as Hsame; subst value. split; [left; reflexivity | exact Hhead].
    + specialize (IH value Hfind). destruct IH as [Hin Htest]. split; [right; exact Hin | exact Htest].
Qed.

Lemma find_none_property : forall {A : Type} (test : A -> bool) (items : list A) (value : A),
  find test items = None -> In value items -> test value = false.
Proof.
  intros A test items. induction items as [|head tail IH]; intros value Hfind Hin.
  - contradiction.
  - simpl in Hfind. destruct (test head) eqn:Hhead.
    + discriminate.
    + destruct Hin as [Hsame | Hin].
      * subst value. exact Hhead.
      * apply (IH value Hfind Hin).
Qed.

Lemma Nonforced_exists_witness : forall n expressions index,
  1 <= n ->
  1 <= index <= n ->
  (forall position, 1 <= position <= n -> TokenInDomain n (Znth position expressions 0)) ->
  ~ ForcedUnknown n expressions index ->
  exists values,
    ExpressionFixedPoint n expressions values /\
    Znth index values 0 <> 0 /\
    Znth 0 values 0 = 0 /\
    In values (AllTernaryLists (Z.to_nat (n + 1))).
Proof.
  intros n expressions index Hpositive HindexRange Hbounds HnotForced.
  set (items := AllTernaryLists (Z.to_nat (n + 1))).
  set (test := NonforcedWitnessB n expressions index).
  destruct (find test items) as [witness |] eqn:Hfind.
  - assert (Hfound := find_some_property test items witness Hfind).
    destruct Hfound as [Hmembership HtestTrue].
    apply (NonforcedWitnessB_true n expressions index witness (ltac:(lia))) in HtestTrue.
    destruct HtestTrue as [Hfixed [Hnonzero Hzero]].
    exists witness.
    split; [exact Hfixed |].
    split; [exact Hnonzero |].
    split; [exact Hzero | exact Hmembership].
  - exfalso. apply HnotForced.
    unfold ForcedUnknown. intros values Hfixed.
    assert (Hnormalized := ExpressionFixedPoint_normalize n expressions values
      (ltac:(lia)) Hbounds Hfixed).
    destruct Hnormalized as [HfixedNormalized HsamePositive].
    set (normalized := NormalizeValues values).
    assert (HnormalizedLength : Zlength normalized = n + 1).
    { unfold normalized. destruct HfixedNormalized as [[Hlength _] _]. exact Hlength. }
    assert (HternaryAll : forall position, 0 <= position < n + 1 ->
        -1 <= Znth position normalized 0 <= 1).
    { intros position Hrange.
      destruct (Z.eq_dec position 0) as [Hzero | Hnonzero].
      - subst.
        assert (HzeroValue : Znth 0 normalized 0 = 0).
        { unfold normalized. apply NormalizeValues_zero.
          intro Hempty. subst values. destruct Hfixed as [[Hlength _] _]. unfold Zlength in Hlength. simpl in Hlength. lia. }
        rewrite HzeroValue. split; lia.
      - assert (HpositivePosition : 1 <= position <= n) by lia.
        unfold normalized. rewrite NormalizeValues_positive by lia.
        exact ((proj2 (proj1 Hfixed)) position HpositivePosition). }
    assert (Hmembership : In normalized items).
    { unfold items. apply AllTernaryLists_complete.
      - rewrite Z2Nat.id by lia. exact HnormalizedLength.
      - intros position Hrange. apply HternaryAll.
        rewrite Z2Nat.id in Hrange by lia. exact Hrange. }
    destruct (Z.eq_dec (Znth index values 0) 0) as [Hzero | Hnonzero].
    + exact Hzero.
    + exfalso.
      assert (HnormalizedNonzero : Znth index normalized 0 <> 0).
      { intro HnormalizedZeroTarget.
        apply Hnonzero.
        rewrite <- (HsamePositive index HindexRange).
        exact HnormalizedZeroTarget. }
      assert (HnormalizedZero : Znth 0 normalized 0 = 0).
      { unfold normalized. apply NormalizeValues_zero.
        intro Hempty. subst values. destruct Hfixed as [[Hlength _] _]. unfold Zlength in Hlength. simpl in Hlength. lia. }
      assert (HtestTrue : test normalized = true).
      { unfold test. apply (proj2 (NonforcedWitnessB_true n expressions index normalized (ltac:(lia)))).
        split; [exact HfixedNormalized |].
        split; [exact HnormalizedNonzero | exact HnormalizedZero]. }
      assert (HtestFalse := find_none_property test items normalized Hfind Hmembership).
      congruence.
Qed.


Definition MergeValues (n : Z) (first second : list Z) : list Z :=
  ListFromFunction n (fun position =>
    if position =? 0 then 0
    else if Znth position first 0 =? 0 then Znth position second 0
    else Znth position first 0).

Lemma MergeValues_zero : forall n first second,
  0 <= n ->
  Znth 0 (MergeValues n first second) 0 = 0.
Proof.
  intros n first second Hnonnegative.
  unfold MergeValues.
  rewrite ListFromFunction_znth by lia.
  destruct (0 =? 0) eqn:Hzero; [reflexivity |].
  rewrite Z.eqb_neq in Hzero. exfalso. exact (Hzero eq_refl).
Qed.

Lemma MergeValues_positive : forall n first second index,
  0 <= n ->
  1 <= index <= n ->
  Znth index (MergeValues n first second) 0 =
    if Znth index first 0 =? 0 then Znth index second 0 else Znth index first 0.
Proof.
  intros n first second index Hnonnegative Hrange.
  unfold MergeValues.
  rewrite ListFromFunction_znth by lia.
  destruct (index =? 0) eqn:HindexZero; [rewrite Z.eqb_eq in HindexZero; lia |].
  reflexivity.
Qed.

Lemma MergeValues_select_nonzero : forall n first second index,
  0 <= n ->
  1 <= index <= n ->
  Znth index first 0 <> 0 ->
  Znth index (MergeValues n first second) 0 = Znth index first 0.
Proof.
  intros n first second index Hnonnegative Hrange Hnonzero.
  rewrite MergeValues_positive by lia.
  destruct (Znth index first 0 =? 0) eqn:Htest.
  - rewrite Z.eqb_eq in Htest. contradiction.
  - reflexivity.
Qed.

Lemma MergeValues_select_zero : forall n first second index,
  0 <= n ->
  1 <= index <= n ->
  Znth index first 0 = 0 ->
  Znth index (MergeValues n first second) 0 = Znth index second 0.
Proof.
  intros n first second index Hnonnegative Hrange Hzero.
  rewrite MergeValues_positive by lia.
  destruct (Znth index first 0 =? 0) eqn:Htest; [reflexivity |].
  rewrite Z.eqb_neq in Htest. contradiction.
Qed.

Lemma MergeValues_fixed : forall n expressions first second,
  0 < n ->
  (forall index, 1 <= index <= n -> TokenInDomain n (Znth index expressions 0)) ->
  ExpressionFixedPoint n expressions first ->
  ExpressionFixedPoint n expressions second ->
  ExpressionFixedPoint n expressions (MergeValues n first second) /\
  (forall index, 1 <= index <= n ->
    Znth index first 0 <> 0 ->
    Znth index (MergeValues n first second) 0 = Znth index first 0) /\
  (forall index, 1 <= index <= n ->
    Znth index first 0 = 0 ->
    Znth index (MergeValues n first second) 0 = Znth index second 0).
Proof.
  intros n expressions first second Hpositive Hbounds Hfirst Hsecond.
  destruct Hfirst as [HfirstThree HfirstFacts].
  destruct Hsecond as [HsecondThree HsecondFacts].
  split.
  - unfold ExpressionFixedPoint, ThreeValued. split.
    + split.
      * unfold MergeValues, ListFromFunction.
        rewrite Zlength_map.
        rewrite Zlength_Zrange by lia.
        lia.
      * intros index Hrange.
        destruct (Z.eq_dec (Znth index first 0) 0) as [HfirstZero | HfirstNonzero].
        -- rewrite MergeValues_select_zero by lia.
           apply (proj2 HsecondThree). exact Hrange.
        -- rewrite MergeValues_select_nonzero by lia.
           apply (proj2 HfirstThree). exact Hrange.
    + intros index Hrange.
      set (token := Znth index expressions 0).
      assert (HtokenBound : TokenInDomain n token) by (apply Hbounds; exact Hrange).
      assert (HfirstRel : Znth index first 0 = OperandValue n first token).
      { specialize (HfirstFacts index Hrange). fold token in HfirstFacts. exact HfirstFacts. }
      assert (HsecondRel : Znth index second 0 = OperandValue n second token).
      { specialize (HsecondFacts index Hrange). fold token in HsecondFacts. exact HsecondFacts. }
      destruct (Z.eq_dec (Znth index first 0) 0) as [HfirstZero | HfirstNonzero].
      * rewrite MergeValues_select_zero by lia.
        destruct (Z.eq_dec token 0) as [HtokenZero | HtokenNonzero].
        { rewrite HtokenZero in HfirstRel, HsecondRel.
          rewrite HtokenZero.
          rewrite OperandValue_const_zero in HfirstRel, HsecondRel.
          rewrite OperandValue_const_zero. exact HsecondRel. }
        { destruct (Z.eq_dec token (n + 1)) as [HtokenPositive | HtokenNotPositive].
          - rewrite HtokenPositive in HfirstRel, HsecondRel.
            rewrite OperandValue_const_pos in HfirstRel, HsecondRel by lia.
            rewrite HtokenPositive.
            rewrite OperandValue_const_pos by lia. exfalso. lia.
          - destruct (Z.eq_dec token (-(n + 1))) as [HtokenNegative | HtokenNotNegative].
            + rewrite HtokenNegative in HfirstRel, HsecondRel.
              rewrite OperandValue_const_neg in HfirstRel, HsecondRel by lia.
              rewrite HtokenNegative.
              rewrite OperandValue_const_neg by lia. exfalso. lia.
            + destruct (Z_lt_ge_dec token 0) as [Hnegative | Hnonnegative].
              * assert (HtargetRange : 1 <= -token <= n) by
                  (unfold TokenInDomain in HtokenBound; lia).
                assert (HtokenNotNegativeConst : token <> -(n + 1)) by lia.
                rewrite OperandValue_neg_var in HfirstRel, HsecondRel by lia.
                rewrite OperandValue_neg_var by lia.
                assert (HtargetFirstZero : Znth (-token) first 0 = 0) by lia.
                rewrite MergeValues_select_zero by lia.
                exact HsecondRel.
              * assert (HtargetRange : 1 <= token <= n) by
                  (unfold TokenInDomain in HtokenBound; lia).
                assert (HtokenNotPositiveConst : token <> n + 1) by lia.
                rewrite OperandValue_self in HfirstRel, HsecondRel by lia.
                rewrite OperandValue_self by lia.
                assert (HtargetFirstZero : Znth token first 0 = 0) by lia.
                rewrite MergeValues_select_zero by lia.
                exact HsecondRel. }
      * rewrite MergeValues_select_nonzero by lia.
        destruct (Z.eq_dec token 0) as [HtokenZero | HtokenNonzero].
        { rewrite HtokenZero in HfirstRel, HsecondRel.
          rewrite HtokenZero.
          rewrite OperandValue_const_zero in HfirstRel, HsecondRel.
          rewrite OperandValue_const_zero. exfalso. exact (HfirstNonzero HfirstRel). }
        { destruct (Z.eq_dec token (n + 1)) as [HtokenPositive | HtokenNotPositive].
          - rewrite HtokenPositive in HfirstRel, HsecondRel.
            rewrite OperandValue_const_pos in HfirstRel, HsecondRel by lia.
            rewrite HtokenPositive.
            rewrite OperandValue_const_pos by lia. exact HfirstRel.
          - destruct (Z.eq_dec token (-(n + 1))) as [HtokenNegative | HtokenNotNegative].
            + rewrite HtokenNegative in HfirstRel, HsecondRel.
              rewrite OperandValue_const_neg in HfirstRel, HsecondRel by lia.
              rewrite HtokenNegative.
              rewrite OperandValue_const_neg by lia. exact HfirstRel.
            + destruct (Z_lt_ge_dec token 0) as [Hnegative | Hnonnegative].
              * assert (HtargetRange : 1 <= -token <= n) by
                  (unfold TokenInDomain in HtokenBound; lia).
                assert (HtokenNotNegativeConst : token <> -(n + 1)) by lia.
                rewrite OperandValue_neg_var in HfirstRel, HsecondRel by lia.
                rewrite OperandValue_neg_var by lia.
                assert (HtargetFirstNonzero : Znth (-token) first 0 <> 0) by lia.
                rewrite MergeValues_select_nonzero by lia.
                exact HfirstRel.
              * assert (HtargetRange : 1 <= token <= n) by
                  (unfold TokenInDomain in HtokenBound; lia).
                assert (HtokenNotPositiveConst : token <> n + 1) by lia.
                rewrite OperandValue_self in HfirstRel, HsecondRel by lia.
                rewrite OperandValue_self by lia.
                assert (HtargetFirstNonzero : Znth token first 0 <> 0) by lia.
                rewrite MergeValues_select_nonzero by lia.
                exact HfirstRel. }
  - split.
    + intros index Hrange Hnonzero.
      apply MergeValues_select_nonzero; [lia | exact Hrange | exact Hnonzero].
    + intros index Hrange Hzero.
      apply MergeValues_select_zero; [lia | exact Hrange | exact Hzero].
Qed.


Lemma ClassifiedVariables_forced_one : forall n expressions states index,
  ClassifiedVariables n expressions states ->
  1 <= index <= n ->
  0 <= Znth index states (-1) ->
  Znth index states (-1) = 1 ->
  ForcedUnknown n expressions index.
Proof.
  intros n expressions states index Hclassified Hrange Hnonnegative Hstate.
  exact (proj1 (Hclassified index Hrange Hnonnegative) Hstate).
Qed.

Lemma ClassifiedVariables_nonforced_zero : forall n expressions states index,
  ClassifiedVariables n expressions states ->
  1 <= index <= n ->
  0 <= Znth index states (-1) ->
  Znth index states (-1) = 0 ->
  ~ ForcedUnknown n expressions index.
Proof.
  intros n expressions states index Hclassified Hrange Hnonnegative Hstate Hforced.
  assert (HstateOne := proj2 (Hclassified index Hrange Hnonnegative) Hforced).
  lia.
Qed.

Lemma Zlength_filter_congruent : forall {A : Type} (items : list A)
    (test1 test2 : A -> bool),
  (forall item, In item items -> test1 item = test2 item) ->
  Zlength (filter test1 items) = Zlength (filter test2 items).
Proof.
  induction items as [|head tail IH]; intros test1 test2 Hsame.
  - reflexivity.
  - replace (filter test1 (head :: tail)) with
      (if test1 head then head :: filter test1 tail else filter test1 tail) by reflexivity.
    replace (filter test2 (head :: tail)) with
      (if test2 head then head :: filter test2 tail else filter test2 tail) by reflexivity.
    destruct (test1 head) eqn:Htest1; destruct (test2 head) eqn:Htest2.
    + change (Zlength (head :: filter test1 tail) = Zlength (head :: filter test2 tail)).
      rewrite Zlength_cons_Z, Zlength_cons_Z.
      rewrite (IH test1 test2).
      * reflexivity.
      * intros item Hmember. apply Hsame. right. exact Hmember.
    + assert (Hbad := Hsame head (or_introl eq_refl)). congruence.
    + assert (Hbad := Hsame head (or_introl eq_refl)). congruence.
    + change (Zlength (filter test1 tail) = Zlength (filter test2 tail)).
      apply IH. intros item Hmember. apply Hsame. right. exact Hmember.
Qed.

Lemma Zlength_filter_implication_le : forall {A : Type} (items : list A)
    (test1 test2 : A -> bool),
  (forall item, In item items -> test1 item = true -> test2 item = true) ->
  Zlength (filter test1 items) <= Zlength (filter test2 items).
Proof.
  induction items as [|head tail IH]; intros test1 test2 Himplication.
  - simpl. lia.
  - replace (filter test1 (head :: tail)) with
      (if test1 head then head :: filter test1 tail else filter test1 tail) by reflexivity.
    replace (filter test2 (head :: tail)) with
      (if test2 head then head :: filter test2 tail else filter test2 tail) by reflexivity.
    destruct (test1 head) eqn:Htest1; destruct (test2 head) eqn:Htest2.
    + change (Zlength (head :: filter test1 tail) <= Zlength (head :: filter test2 tail)).
      rewrite Zlength_cons_Z, Zlength_cons_Z.
      apply Z.add_le_mono.
      * apply IH. intros item Hmember Htrue.
        exact (Himplication item (or_intror Hmember) Htrue).
      * lia.
    + assert (Htest2True := Himplication head (or_introl eq_refl) Htest1).
      congruence.
    + change (Zlength (filter test1 tail) <= Zlength (head :: filter test2 tail)).
      rewrite Zlength_cons_Z.
      pose proof (Zlength_nonneg (filter test2 tail)).
      assert (Htail : Zlength (filter test1 tail) <= Zlength (filter test2 tail)).
      { apply IH. intros item Hmember Htrue.
        exact (Himplication item (or_intror Hmember) Htrue). }
      lia.
    + change (Zlength (filter test1 tail) <= Zlength (filter test2 tail)).
      apply IH. intros item Hmember Htrue.
      exact (Himplication item (or_intror Hmember) Htrue).
Qed.

Lemma UnknownCount_eq_ClassifiedUnknownCount_of_pointwise :
  forall n values states,
  (forall index, 1 <= index <= n ->
    (Znth index values 0 = 0 <-> Znth index states (-1) = 1)) ->
  UnknownCount n values = ClassifiedUnknownCount n states.
Proof.
  intros n values states Hpointwise.
  unfold UnknownCount, ClassifiedUnknownCount.
  apply Zlength_filter_congruent.
  intros index Hmembership.
  apply In_Zrange in Hmembership.
  assert (Hrange : 1 <= index <= n) by lia.
  specialize (Hpointwise index Hrange).
  destruct (Znth index values 0 =? 0) eqn:HvalueTest;
  destruct (Znth index states (-1) =? 1) eqn:HstateTest.
  - reflexivity.
  - apply Z.eqb_eq in HvalueTest. apply Z.eqb_neq in HstateTest.
    exfalso. apply HstateTest. apply Hpointwise. exact HvalueTest.
  - apply Z.eqb_neq in HvalueTest. apply Z.eqb_eq in HstateTest.
    exfalso. apply HvalueTest. apply Hpointwise. exact HstateTest.
  - reflexivity.
Qed.

Lemma ClassifiedUnknownCount_le_UnknownCount_of_forced :
  forall n expressions states values,
  ExpressionFixedPoint n expressions values ->
  (forall index, 1 <= index <= n ->
    Znth index states (-1) = 1 -> ForcedUnknown n expressions index) ->
  ClassifiedUnknownCount n states <= UnknownCount n values.
Proof.
  intros n expressions states values Hfixed HforcedByState.
  unfold ClassifiedUnknownCount, UnknownCount.
  apply Zlength_filter_implication_le.
  intros index Hmembership HstateTest.
  apply In_Zrange in Hmembership.
  assert (Hrange : 1 <= index <= n) by lia.
  apply Z.eqb_eq in HstateTest.
  apply Z.eqb_eq.
  apply (HforcedByState index Hrange HstateTest).
  exact Hfixed.
Qed.


Fixpoint FoldUpperWitnessNat (n : Z) (expressions states : list Z)
    (processed : nat) {struct processed} : list Z :=
  match processed with
  | O => ListFromFunction n (CanonicalFunction n expressions)
  | S rest =>
      let current := FoldUpperWitnessNat n expressions states rest in
      let position := Z.of_nat rest + 1 in
      if Znth position states (-1) =? 1 then current
      else
        match find (NonforcedWitnessB n expressions position)
              (AllTernaryLists (Z.to_nat (n + 1))) with
        | Some witness => MergeValues n current witness
        | None => current
        end
  end.

Lemma FoldUpperWitnessNat_spec : forall processed n expressions states,
  1 <= n ->
  (processed <= Z.to_nat n)%nat ->
  (forall index, 1 <= index <= n -> TokenInDomain n (Znth index expressions 0)) ->
  ClassifiedVariables n expressions states ->
  (forall index, 1 <= index <= n -> 0 <= Znth index states (-1)) ->
  ExpressionFixedPoint n expressions (FoldUpperWitnessNat n expressions states processed) /\
  forall index, 1 <= index <= Z.of_nat processed ->
    (Znth index states (-1) = 1 ->
      Znth index (FoldUpperWitnessNat n expressions states processed) 0 = 0) /\
    (Znth index states (-1) <> 1 ->
      Znth index (FoldUpperWitnessNat n expressions states processed) 0 <> 0).
Proof.
  induction processed as [|processed IH]; intros n expressions states Hpositive Hprocessed Hbounds Hclassified Hnonnegative.
  - simpl.
    split.
    + apply CanonicalValues_fixed; assumption.
    + intros index Hempty. exfalso. lia.
  - simpl.
    set (current := FoldUpperWitnessNat n expressions states processed).
    set (position := Z.of_nat processed + 1).
    assert (HprocessedPrevious : (processed <= Z.to_nat n)%nat) by lia.
    assert (Hprevious := IH n expressions states Hpositive HprocessedPrevious Hbounds Hclassified Hnonnegative).
    fold current in Hprevious.
    destruct Hprevious as [HcurrentFixed HcurrentGood].
    assert (HpositionRange : 1 <= position <= n).
    { unfold position.
      pose proof (Zofnat_nonneg_local processed) as Hzprocessed.
      assert (Hznat : Z.of_nat (Z.to_nat n) = n) by (apply Z2Nat.id; lia).
      assert (Hsucc : Z.of_nat (S processed) = Z.of_nat processed + 1) by
        (rewrite Nat2Z.inj_succ; reflexivity).
      pose proof (proj1 (Nat2Z.inj_le (S processed) (Z.to_nat n))) as HzleFn.
      assert (Hzle : Z.of_nat (S processed) <= Z.of_nat (Z.to_nat n)) by
        (apply HzleFn; exact Hprocessed).
      lia. }
    assert (HpositionNonnegative : 0 <= Znth position states (-1)) by
      (apply Hnonnegative; exact HpositionRange).
    destruct (Znth position states (-1) =? 1) eqn:HpositionTest.
    + fold current.
      split.
      * exact HcurrentFixed.
      * intros index Hrange.
        destruct (Z.eq_dec index position) as [Hsame | Hdifferent].
        { subst index. split.
          - intros _.
            apply (ClassifiedVariables_forced_one n expressions states position
              Hclassified HpositionRange HpositionNonnegative).
            apply Z.eqb_eq. exact HpositionTest.
            exact HcurrentFixed.
          - intro HstateNotOne.
            apply Z.eqb_eq in HpositionTest. contradiction. }
        { assert (HindexPreviousRange : 1 <= index <= Z.of_nat processed).
          { pose proof (Nat2Z.inj_succ processed) as HsuccRange.
            unfold position in Hdifferent.
            lia. }
          exact (HcurrentGood index HindexPreviousRange). }
    + fold current.
      assert (HnotForced : ~ ForcedUnknown n expressions position).
      { intro Hforced.
        assert (HstateOne := proj2 (Hclassified position HpositionRange HpositionNonnegative) Hforced).
        apply Z.eqb_neq in HpositionTest.
        contradiction. }
      set (items := AllTernaryLists (Z.to_nat (n + 1))).
      set (test := NonforcedWitnessB n expressions position).
      destruct (find test items) as [witness |] eqn:Hfind.
      * assert (Hfound := find_some_property test items witness Hfind).
        destruct Hfound as [Hmembership HtestTrue].
        apply (NonforcedWitnessB_true n expressions position witness (ltac:(lia))) in HtestTrue.
        destruct HtestTrue as [HwitnessFixed [HwitnessNonzero HwitnessZero]].
        assert (Hmerged := MergeValues_fixed n expressions current witness
          (ltac:(lia)) Hbounds HcurrentFixed HwitnessFixed).
        destruct Hmerged as [HmergedFixed [HselectNonzero HselectZero]].
        fold (MergeValues n current witness) in HmergedFixed, HselectNonzero, HselectZero.
        split.
        -- exact HmergedFixed.
        -- intros index Hrange.
           destruct (Z.eq_dec index position) as [Hsame | Hdifferent].
           ++ subst index.
              split.
              ** intro HstateOne.
                 exfalso. apply Z.eqb_neq in HpositionTest.
                 exact (HpositionTest HstateOne).
              ** intro HstateNotOne.
                 destruct (Z.eq_dec (Znth position current 0) 0) as [HcurrentZero | HcurrentNonzero].
                 { rewrite (HselectZero position HpositionRange) by lia.
                   exact HwitnessNonzero. }
                 { rewrite (HselectNonzero position HpositionRange) by lia.
                   exact HcurrentNonzero. }
           ++ assert (HindexPreviousRange : 1 <= index <= Z.of_nat processed).
              { pose proof (Nat2Z.inj_succ processed) as HsuccRange.
                unfold position in Hdifferent.
                lia. }
              assert (HindexFullRange : 1 <= index <= n).
              { assert (HposRange := HpositionRange).
                unfold position in HposRange.
                lia. }
              assert (HgoodPrevious := HcurrentGood index HindexPreviousRange).
              destruct HgoodPrevious as [HforcedZero HnonforcedNonzero].
              split.
              ** intro HstateOne.
                 assert (HcurrentIndexZero := HforcedZero HstateOne).
                 rewrite (HselectZero index HindexFullRange) by lia.
                 apply (ClassifiedVariables_forced_one n expressions states index
                   Hclassified HindexFullRange (Hnonnegative index HindexFullRange) HstateOne).
                 exact HwitnessFixed.
              ** intro HstateNotOne.
                 assert (HcurrentIndexNonzero := HnonforcedNonzero HstateNotOne).
                 rewrite (HselectNonzero index HindexFullRange) by lia.
                 exact HcurrentIndexNonzero.
      * exfalso.
        assert (Hexisting := Nonforced_exists_witness n expressions position
          Hpositive HpositionRange Hbounds HnotForced).
        destruct Hexisting as [witness [HwitnessFixed [HwitnessNonzero [HwitnessZero Hmembership]]]].
        assert (HtestTrue : test witness = true).
        { unfold test.
          apply (proj2 (NonforcedWitnessB_true n expressions position witness (ltac:(lia)))).
          split; [exact HwitnessFixed |].
          split; [exact HwitnessNonzero | exact HwitnessZero]. }
        assert (HtestFalse := find_none_property test items witness Hfind Hmembership).
        congruence.
Qed.

Lemma ClassifiedVariables_upper_witness : forall n expressions states,
  1 <= n ->
  (forall index, 1 <= index <= n -> TokenInDomain n (Znth index expressions 0)) ->
  ClassifiedVariables n expressions states ->
  (forall index, 1 <= index <= n -> 0 <= Znth index states (-1)) ->
  exists values,
    ExpressionFixedPoint n expressions values /\
    forall index, 1 <= index <= n ->
      (Znth index values 0 = 0 <-> Znth index states (-1) = 1).
Proof.
  intros n expressions states Hpositive Hbounds Hclassified Hnonnegative.
  set (processed := Z.to_nat n).
  set (values := FoldUpperWitnessNat n expressions states processed).
  assert (Hspec := FoldUpperWitnessNat_spec processed n expressions states
    Hpositive (ltac:(unfold processed; lia)) Hbounds Hclassified Hnonnegative).
  fold values in Hspec.
  destruct Hspec as [Hfixed Hgood].
  exists values.
  split; [exact Hfixed |].
  intros index Hrange.
  assert (HrangeProcessed : 1 <= index <= Z.of_nat processed).
  { unfold processed. rewrite Z2Nat.id by lia. exact Hrange. }
  assert (Hproperties := Hgood index HrangeProcessed).
  destruct Hproperties as [HstateOneZero HstateNotOneNonzero].
  split.
  - intro HvalueZero.
    destruct (Z.eq_dec (Znth index states (-1)) 1) as [HstateOne | HstateNotOne].
    + exact HstateOne.
    + exfalso. apply (HstateNotOneNonzero HstateNotOne). exact HvalueZero.
  - intro HstateOne. exact (HstateOneZero HstateOne).
Qed.


Lemma PathSign_sym : forall prefix total, PathSign prefix total = PathSign total prefix.
Proof.
  intros prefix total.
  unfold PathSign.
  destruct (Z.eqb prefix total) eqn:Hpt;
    destruct (Z.eqb total prefix) eqn:Htp;
    try rewrite Z.eqb_eq in *; try rewrite Z.eqb_neq in *; lia.
Qed.

Lemma EliminateFunctionInvariant_partial : forall remaining variableCount current
    original currentExpressions rules,
  1 <= current ->
  current + Z.of_nat remaining <= variableCount + 1 ->
  EliminationInvariant variableCount current original currentExpressions rules ->
  let result := EliminateFunction variableCount remaining current currentExpressions rules in
  EliminationInvariant variableCount (current + Z.of_nat remaining) original
    (fst result) (snd result).
Proof.
  induction remaining as [|remaining IH]; intros variableCount current original currentExpressions rules
    HcurrentLower Hremaining Hinvariant.
  - simpl. replace (current + 0) with current by lia. exact Hinvariant.
  - assert (HnatSucc : Z.of_nat (S remaining) = Z.of_nat remaining + 1) by
      (rewrite Nat2Z.inj_succ; reflexivity).
    rewrite HnatSucc in Hremaining.
    rewrite HnatSucc.
    replace (current + (Z.of_nat remaining + 1)) with (current + 1 + Z.of_nat remaining) by lia.
    simpl.
    assert (HcurrentUpper : current <= variableCount) by lia.
    assert (Hstep := EliminationStepInvariant variableCount current original currentExpressions rules
      (conj HcurrentLower HcurrentUpper) Hinvariant).
    apply IH.
    + lia.
    + lia.
    + exact Hstep.
Qed.

Lemma CanonicalFunction_active_same_parity_not_forced : forall n start vertex depth parity
    expressions states path,
  1 <= n ->
  (forall idx, 1 <= idx <= n -> TokenInDomain n (Znth idx expressions 0)) ->
  0 <= depth ->
  depth <= Zlength path ->
  CurrentDependencyWalk n start vertex depth parity expressions states path ->
  1 <= vertex <= n ->
  Znth vertex states (-1) < -1 ->
  Znth vertex states (-1) = -2 - parity ->
  ~ ForcedUnknown n expressions vertex.
Proof.
  intros n start vertex depth parity expressions states path Hn Hbounds Hdepth HpathLen Hwalk
    HvertexRange Hactive Hsame.
  pose proof Hwalk as HwalkCopy.
  destruct Hwalk as [HzeroCase [Hfirst [Hnodup [Hparity [Hslots Hextra]]]]].
  assert (HnPos : 0 < n) by lia.
  assert (HparityBounds : 0 <= parity <= 1).
  { pose proof (NegationsAlong_bounds expressions path depth) as Hb. lia. }
  assert (HvertexIn := Hextra vertex HvertexRange Hactive).
  destruct (In_sublist0_index path depth vertex Hdepth HvertexIn)
    as [terminalIndex [HterminalIndex HterminalPath]].
  pose proof (Hslots terminalIndex HterminalIndex) as HterminalSlot.
  destruct HterminalSlot as [HterminalNodeRange [HterminalState _]].
  rewrite HterminalPath in HterminalState.
  assert (HparityTerminal : NegationsAlong expressions path terminalIndex = parity) by lia.
  assert (HparityDepth : NegationsAlong expressions path depth = parity) by lia.
  assert (HdepthPos : 0 < depth) by lia.
  destruct (ZInterval_max_index terminalIndex depth (fun slot => Znth slot path 0) (proj2 HterminalIndex))
    as [maxIndex [HmaxLower [HmaxUpper HmaxProperty]]].
  set (maxNode := Znth maxIndex path 0).
  assert (HmaxIndexRange : 0 <= maxIndex < depth) by lia.
  assert (HmaxPath : Znth maxIndex path 0 = maxNode) by reflexivity.
  pose proof (Hslots maxIndex HmaxIndexRange) as HmaxSlot.
  rewrite HmaxPath in HmaxSlot.
  destruct HmaxSlot as [HmaxNodeRange [_ HmaxEdge]].
  assert (HmaxNodeRange' : 1 <= maxNode <= n) by exact HmaxNodeRange.
  assert (HmaxPrefix : forall slot, terminalIndex <= slot /\ slot < depth ->
      slot <> maxIndex -> Znth slot path 0 < maxNode).
  { intros slot Hslot Hdifferent.
    pose proof (HmaxProperty slot Hslot) as Hle.
    assert (HslotRange : 0 <= slot /\ slot < depth) by lia.
    assert (HsameIf : Znth slot path 0 = maxNode -> slot = maxIndex).
    { intro Hvalue; exact (Znth_NoDup_ne path depth slot maxIndex Hdepth HpathLen Hnodup
        HslotRange HmaxIndexRange Hvalue). }
    assert (HnodeLtOrEq : Znth slot path 0 < maxNode \/ Znth slot path 0 = maxNode) by lia.
    destruct HnodeLtOrEq as [Hlt | Heq]; [exact Hlt |].
    exfalso. apply Hdifferent. exact (HsameIf Heq). }
  set (original := fun idx => Znth idx expressions 0).
  set (first := Z.to_nat (maxNode - 1)).
  set (partial := EliminateFunction n first 1 original ZeroFunction).
  set (partialExpr := fst partial).
  set (partialRules := snd partial).
  assert (HfirstNat : Z.of_nat first = maxNode - 1) by
    (unfold first; apply Z2Nat.id; lia).
  assert (HpartialEnd : 1 + Z.of_nat first = maxNode) by lia.
  assert (HpartialInvariant : EliminationInvariant n maxNode original partialExpr partialRules).
  { pose proof (EliminationInvariant_initial n expressions Hn Hbounds) as Hinit.
    pose proof (EliminateFunctionInvariant_partial first n 1 original original ZeroFunction
      (ltac:(lia)) (ltac:(rewrite HpartialEnd; lia)) Hinit) as Hstep.
    unfold partial, partialExpr, partialRules, first.
    rewrite HpartialEnd in Hstep.
    exact Hstep. }
  destruct HpartialInvariant as [HpartialBound [HpartialAbove [HpartialReady HpartialMain]]].
  set (seed := fun idx => if Z.eqb idx maxNode then 1 else 0).
  set (vsat := BackRangeFunction n first 1 partialRules seed).
  assert (HseedOutside : forall idx, 1 + Z.of_nat first <= idx /\ idx <= n ->
      BackPrefixGood n maxNode partialRules seed idx).
  { intros idx Hrange. unfold BackPrefixGood. split.
    - unfold seed. destruct (Z.eqb idx maxNode) eqn:Heq; split; lia.
    - intro Hlt. rewrite HpartialEnd in Hrange. lia. }
  assert (HvsatPrefix : forall idx, 1 <= idx /\ idx <= n ->
      BackPrefixGood n maxNode partialRules vsat idx).
  { intros idx Hrange.
    unfold vsat.
    apply (BackPrefixFunction_spec first n 1 maxNode partialRules seed (ltac:(lia))
      (ltac:(rewrite HpartialEnd; lia)) (ltac:(lia)) HpartialReady HseedOutside idx Hrange). }
  assert (HvsatBounds : forall idx, 1 <= idx /\ idx <= n -> -1 <= vsat idx /\ vsat idx <= 1).
  { intros idx Hrange. exact (proj1 (HvsatPrefix idx Hrange)). }
  assert (HvsatProcessed : SatisfiesProcessed n maxNode partialRules vsat).
  { intros idx Hrange.
    exact (proj2 (HvsatPrefix idx (ltac:(split; lia))) (proj2 Hrange)). }
  pose proof (HpartialMain vsat HvsatProcessed) as HpartialEquiv.
  destruct HpartialEquiv as [HprocessedFixed HunprocessedEquiv].
  assert (HvsatMax : vsat maxNode = 1).
  { unfold vsat.
    rewrite (BackRangeFunction_above first n 1 partialRules seed maxNode) by
      (rewrite HpartialEnd; lia).
    unfold seed.
    destruct (Z.eqb maxNode maxNode) eqn:Heq; [reflexivity |].
    rewrite Z.eqb_neq in Heq. exfalso. exact (Heq eq_refl). }
  assert (HvsatAbove : forall idx, maxNode < idx /\ idx <= n -> vsat idx = 0).
  { intros idx Hrange.
    unfold vsat.
    rewrite (BackRangeFunction_above first n 1 partialRules seed idx) by
      (rewrite HpartialEnd; lia).
    unfold seed.
    destruct (Z.eqb idx maxNode) eqn:Heq.
    - rewrite Z.eqb_eq in Heq. exfalso. lia.
    - reflexivity. }
  assert (HlocalExceptMax : forall slot, terminalIndex <= slot /\ slot < depth ->
      slot <> maxIndex ->
      vsat (Znth slot path 0) =
        OperandValueF n vsat (original (Znth slot path 0))).
  { intros slot Hslot Hdifferent.
    pose proof (Hslots slot (ltac:(lia))) as HslotInfo.
    destruct HslotInfo as [HnodeRange _].
    pose proof (HmaxPrefix slot Hslot Hdifferent) as HnodeLt.
    apply HprocessedFixed.
    split; [exact (proj1 HnodeRange) | exact HnodeLt]. }
  assert (HvalueBeforeMax : forall slot, terminalIndex <= slot /\ slot <= maxIndex ->
      vsat (Znth slot path 0) =
        PathSign (NegationsAlong expressions path slot)
          (NegationsAlong expressions path maxIndex) * 1).
  { intros slot Hslot.
    destruct (Z.eq_dec slot maxIndex) as [HsameIndex | HdifferentIndex].
    - subst slot.
      rewrite HmaxPath.
      rewrite HvsatMax.
      rewrite PathSign_self.
      ring.
    - assert (HslotLt : slot < maxIndex) by lia.
      assert (HlocalForBefore : forall q, slot <= q /\ q < maxIndex ->
          vsat (Znth q path 0) = OperandValueF n vsat (original (Znth q path 0))).
      { intros q Hq. assert (HqTerminal : terminalIndex <= q /\ q < depth) by (split; lia).
        assert (HqDifferent : q <> maxIndex) by lia.
        exact (HlocalExceptMax q HqTerminal HqDifferent). }
      pose proof (CurrentDependencyWalk_valueF_to_later n start vertex depth parity expressions
        states path vsat slot maxIndex HwalkCopy Hdepth (ltac:(lia)) HslotLt HmaxUpper) as Hrel.
      specialize (Hrel HlocalForBefore).
      rewrite Hrel.
      rewrite HmaxPath.
      rewrite HvsatMax.
      ring. }
  assert (HvertexVsat : vsat vertex =
      PathSign (NegationsAlong expressions path terminalIndex)
        (NegationsAlong expressions path maxIndex) * 1).
  { assert (HterminalBefore : terminalIndex <= terminalIndex /\ terminalIndex <= maxIndex) by (split; lia).
    pose proof (HvalueBeforeMax terminalIndex HterminalBefore) as Hvalue.
    rewrite HterminalPath in Hvalue. exact Hvalue. }
  assert (HvertexVsatDepth : vsat vertex =
      PathSign (NegationsAlong expressions path depth)
        (NegationsAlong expressions path maxIndex) * 1).
  { rewrite HvertexVsat.
    rewrite HparityTerminal, HparityDepth.
    reflexivity. }
  assert (HlastFormula : vsat (Znth (depth - 1) path 0) =
      PathSign (NegationsAlong expressions path (depth - 1))
        (NegationsAlong expressions path maxIndex) * 1).
  { destruct (Z.eq_dec (depth - 1) maxIndex) as [HsameLast | HdifferentLast].
    - subst maxIndex.
      rewrite HmaxPath.
      rewrite HvsatMax.
      rewrite PathSign_self.
      ring.
    - assert (HlastRange : 0 <= depth - 1 < depth) by lia.
      assert (HlastTerminal : terminalIndex <= depth - 1 /\ depth - 1 < depth) by (split; lia).
      assert (HlastLocal := HlocalExceptMax (depth - 1) HlastTerminal HdifferentLast).
      pose proof (Hslots (depth - 1) HlastRange) as HlastSlot.
      destruct HlastSlot as [HlastNode [_ HlastEdge]].
      assert (Htest : depth - 1 + 1 <? depth = false) by (apply Z.ltb_nlt; lia).
      rewrite Htest in HlastEdge.
      set (lastNode := Znth (depth - 1) path 0).
      assert (HlastNodeEq : Znth (depth - 1) path 0 = lastNode) by reflexivity.
      set (token := Znth lastNode expressions 0).
      assert (HtokenEq : Znth lastNode expressions 0 = token) by
        (unfold token; reflexivity).
      assert (HtokenAbs : Z.abs token = vertex) by
        (rewrite <- HtokenEq; unfold lastNode; exact HlastEdge).
      assert (HexprVar : token = if token <? 0 then - vertex else vertex).
      { destruct (Z_lt_dec token 0) as [Hneg | HnotNeg].
        - assert (HtestToken : token <? 0 = true) by (apply Z.ltb_lt; exact Hneg).
          rewrite HtestToken.
          assert (Habs : Z.abs token = - token) by (apply Z.abs_neq; lia).
          lia.
        - assert (HtestToken : token <? 0 = false) by (apply Z.ltb_nlt; exact HnotNeg).
          rewrite HtestToken.
          assert (Hnonneg : 0 <= token) by lia.
          assert (Habs : Z.abs token = token) by (apply Z.abs_eq; lia).
          lia. }
      assert (HlocalLast : vsat lastNode = OperandValueF n vsat token) by
        (rewrite <- HlastNodeEq; rewrite <- HtokenEq; exact HlastLocal).
      rewrite HlocalLast.
      rewrite HexprVar.
      pose proof (NegationsAlong_bounds expressions path (depth - 1)) as HlastBounds.
      pose proof (NegationsAlong_bounds expressions path depth) as HdepthBounds.
      pose proof (NegationsAlong_succ expressions path (depth - 1) (ltac:(lia))) as Hsucc.
      replace (depth - 1 + 1) with depth in Hsucc by lia.
      change (NegationsAlong expressions path depth =
        (NegationsAlong expressions path (depth - 1) + (if token <? 0 then 1 else 0)) mod 2) in Hsucc.
      destruct (token <? 0) eqn:HtokenTest.
      +         assert (HdepthNe : NegationsAlong expressions path depth <>
            NegationsAlong expressions path (depth - 1)) by
          (exact (mod2_add1_ne (NegationsAlong expressions path (depth - 1))
            (NegationsAlong expressions path depth) HlastBounds HdepthBounds Hsucc)).
        assert (HsignEq := PathSign_neg_mul_eq
          (NegationsAlong expressions path (depth - 1))
          (NegationsAlong expressions path depth)
          (NegationsAlong expressions path maxIndex)
          HlastBounds HdepthBounds (NegationsAlong_bounds expressions path maxIndex) HdepthNe).
        rewrite (OperandValueF_neg_var n vsat (- vertex) HnPos (ltac:(lia)) (ltac:(intro Hb; lia))).
        replace (- (- vertex)) with vertex by ring.
        rewrite HvertexVsatDepth.
        replace (- (PathSign (NegationsAlong expressions path depth)
          (NegationsAlong expressions path maxIndex) * 1)) with
          (- PathSign (NegationsAlong expressions path depth)
          (NegationsAlong expressions path maxIndex)) by ring.
        rewrite HsignEq.
        ring.
      +         assert (HdepthSame : NegationsAlong expressions path depth =
            NegationsAlong expressions path (depth - 1)) by
          (exact (mod2_add0_eq (NegationsAlong expressions path (depth - 1))
            (NegationsAlong expressions path depth) HlastBounds HdepthBounds Hsucc)).
        assert (HsignEq := PathSign_pos_mul_eq
          (NegationsAlong expressions path (depth - 1))
          (NegationsAlong expressions path depth)
          (NegationsAlong expressions path maxIndex)
          HlastBounds HdepthBounds (NegationsAlong_bounds expressions path maxIndex) HdepthSame).
        rewrite (OperandValueF_pos_var n vsat vertex HnPos (ltac:(lia)) (ltac:(intro Hb; lia))).
        rewrite HvertexVsatDepth.
        rewrite HsignEq.
        ring. }
  assert (HvalueAfterMax : forall slot, maxIndex <= slot /\ slot < depth ->
      vsat (Znth slot path 0) =
        PathSign (NegationsAlong expressions path slot)
          (NegationsAlong expressions path maxIndex) * 1).
  { intros slot Hslot.
    destruct (Z.eq_dec slot maxIndex) as [HsameIndex | HdifferentIndex].
    - subst slot.
      rewrite HmaxPath.
      rewrite HvsatMax.
      rewrite PathSign_self.
      ring.
    - assert (HslotGreater : maxIndex < slot) by lia.
      destruct (Z.eq_dec slot (depth - 1)) as [HsameLast | HdifferentSlotLast].
      + subst slot. exact HlastFormula.
      + assert (HslotLtLast : slot < depth - 1) by lia.
        assert (HlocalForAfter : forall q, slot <= q /\ q < depth - 1 ->
            vsat (Znth q path 0) = OperandValueF n vsat (original (Znth q path 0))).
        { intros q Hq. assert (HqTerminal : terminalIndex <= q /\ q < depth) by (split; lia).
          assert (HqDifferent : q <> maxIndex) by lia.
          exact (HlocalExceptMax q HqTerminal HqDifferent). }
        pose proof (CurrentDependencyWalk_valueF_to_later n start vertex depth parity expressions
          states path vsat slot (depth - 1) HwalkCopy Hdepth (ltac:(lia)) HslotLtLast (ltac:(lia))) as Hrel.
        specialize (Hrel HlocalForAfter).
        rewrite Hrel.
        rewrite HlastFormula.
        pose proof (PathSign_mul (NegationsAlong expressions path slot)
          (NegationsAlong expressions path (depth - 1))
          (NegationsAlong expressions path maxIndex)
          (NegationsAlong_bounds expressions path slot)
          (NegationsAlong_bounds expressions path (depth - 1))
          (NegationsAlong_bounds expressions path maxIndex)) as Hmul.
        rewrite <- Hmul.
        ring. }
  assert (HcycleValue : forall slot, terminalIndex <= slot /\ slot < depth ->
      vsat (Znth slot path 0) =
        PathSign (NegationsAlong expressions path slot)
          (NegationsAlong expressions path maxIndex) * 1).
  { intros slot Hslot.
    destruct (Z_le_gt_dec slot maxIndex) as [Hle | Hgt].
    - assert (HslotBefore : terminalIndex <= slot /\ slot <= maxIndex) by (split; lia).
      exact (HvalueBeforeMax slot HslotBefore).
    - assert (HslotAfter : maxIndex <= slot /\ slot < depth) by (split; lia).
      exact (HvalueAfterMax slot HslotAfter). }
  assert (HOperandOriginalMax : OperandValueF n vsat (original maxNode) = 1).
  { set (token := original maxNode).
    assert (HtokenEq : Znth maxNode expressions 0 = token) by
      (unfold token, original; reflexivity).
    assert (HedgeAbs : Z.abs token = if maxIndex + 1 <? depth
        then Znth (maxIndex + 1) path 0 else vertex).
    { rewrite <- HtokenEq. exact HmaxEdge. }
    destruct (maxIndex + 1 <? depth) eqn:HnextTest.
    - set (nextNode := Znth (maxIndex + 1) path 0).
      assert (HnextEq : Znth (maxIndex + 1) path 0 = nextNode) by reflexivity.
      pose proof (Hslots (maxIndex + 1) (ltac:(apply Z.ltb_lt in HnextTest; lia))) as HnextSlot.
      destruct HnextSlot as [HnextRange _].
      rewrite HnextEq in HnextRange, HedgeAbs.
      assert (HnextRangeCycle : terminalIndex <= maxIndex + 1 /\ maxIndex + 1 < depth).
      { split; [lia | apply Z.ltb_lt in HnextTest; lia]. }
      assert (HnextValue := HcycleValue (maxIndex + 1) HnextRangeCycle).
      rewrite HnextEq in HnextValue.
      assert (HexprVar : token = if token <? 0 then - nextNode else nextNode).
      { destruct (Z_lt_dec token 0) as [Hneg | HnotNeg].
        - assert (Htest : token <? 0 = true) by (apply Z.ltb_lt; exact Hneg).
          rewrite Htest.
          assert (Habs : Z.abs token = - token) by (apply Z.abs_neq; lia).
          lia.
        - assert (Htest : token <? 0 = false) by (apply Z.ltb_nlt; exact HnotNeg).
          rewrite Htest.
          assert (Hnonneg : 0 <= token) by lia.
          assert (Habs : Z.abs token = token) by (apply Z.abs_eq; lia).
          lia. }
      rewrite HexprVar.
      pose proof (NegationsAlong_bounds expressions path maxIndex) as HmaxBounds.
      pose proof (NegationsAlong_bounds expressions path (maxIndex + 1)) as HnextBounds.
      pose proof (NegationsAlong_succ expressions path maxIndex (ltac:(lia))) as Hsucc.
      change (NegationsAlong expressions path (maxIndex + 1) =
        (NegationsAlong expressions path maxIndex + (if token <? 0 then 1 else 0)) mod 2) in Hsucc.
      destruct (token <? 0) eqn:HtokenTest.
      +         assert (HnextNe : NegationsAlong expressions path (maxIndex + 1) <>
            NegationsAlong expressions path maxIndex) by
          (exact (mod2_add1_ne (NegationsAlong expressions path maxIndex)
            (NegationsAlong expressions path (maxIndex + 1)) HmaxBounds HnextBounds Hsucc)).
        assert (HsignEq := PathSign_neg_mul_eq
          (NegationsAlong expressions path maxIndex)
          (NegationsAlong expressions path (maxIndex + 1))
          (NegationsAlong expressions path maxIndex)
          HmaxBounds HnextBounds HmaxBounds HnextNe).
        rewrite PathSign_self in HsignEq.
        rewrite (OperandValueF_neg_var n vsat (- nextNode) HnPos (ltac:(pose proof HnextRange; lia))
          (ltac:(pose proof HnextRange; intro Hb; lia))).
        replace (- (- nextNode)) with nextNode by ring.
        rewrite HnextValue.
        replace (- (PathSign (NegationsAlong expressions path (maxIndex + 1))
          (NegationsAlong expressions path maxIndex) * 1)) with
          (- PathSign (NegationsAlong expressions path (maxIndex + 1))
          (NegationsAlong expressions path maxIndex)) by ring.
        rewrite HsignEq.
        ring.
      +         assert (HnextSame : NegationsAlong expressions path (maxIndex + 1) =
            NegationsAlong expressions path maxIndex) by
          (exact (mod2_add0_eq (NegationsAlong expressions path maxIndex)
            (NegationsAlong expressions path (maxIndex + 1)) HmaxBounds HnextBounds Hsucc)).
        assert (HsignEq := PathSign_pos_mul_eq
          (NegationsAlong expressions path maxIndex)
          (NegationsAlong expressions path (maxIndex + 1))
          (NegationsAlong expressions path maxIndex)
          HmaxBounds HnextBounds HmaxBounds HnextSame).
        rewrite (OperandValueF_pos_var n vsat nextNode HnPos (ltac:(pose proof HnextRange; lia))
          (ltac:(pose proof HnextRange; intro Hb; lia))).
        rewrite HnextValue.
        rewrite HsignEq.
        rewrite PathSign_self.
        ring.
    - assert (HnextDepth : maxIndex + 1 = depth) by
        (apply Z.ltb_nlt in HnextTest; lia).
      assert (HexprVar : token = if token <? 0 then - vertex else vertex).
      { destruct (Z_lt_dec token 0) as [Hneg | HnotNeg].
        - assert (Htest : token <? 0 = true) by (apply Z.ltb_lt; exact Hneg).
          rewrite Htest.
          assert (Habs : Z.abs token = - token) by (apply Z.abs_neq; lia).
          lia.
        - assert (Htest : token <? 0 = false) by (apply Z.ltb_nlt; exact HnotNeg).
          rewrite Htest.
          assert (Hnonneg : 0 <= token) by lia.
          assert (Habs : Z.abs token = token) by (apply Z.abs_eq; lia).
          lia. }
      rewrite HexprVar.
      pose proof (NegationsAlong_bounds expressions path maxIndex) as HmaxBounds.
      pose proof (NegationsAlong_bounds expressions path depth) as HdepthBounds.
      pose proof (NegationsAlong_succ expressions path maxIndex (ltac:(lia))) as Hsucc.
      replace (maxIndex + 1) with depth in Hsucc by lia.
      change (NegationsAlong expressions path depth =
        (NegationsAlong expressions path maxIndex + (if token <? 0 then 1 else 0)) mod 2) in Hsucc.
      destruct (token <? 0) eqn:HtokenTest.
      +         assert (HdepthNe : NegationsAlong expressions path depth <>
            NegationsAlong expressions path maxIndex) by
          (exact (mod2_add1_ne (NegationsAlong expressions path maxIndex)
            (NegationsAlong expressions path depth) HmaxBounds HdepthBounds Hsucc)).
        assert (HsignEq := PathSign_neg_mul_eq
          (NegationsAlong expressions path maxIndex)
          (NegationsAlong expressions path depth)
          (NegationsAlong expressions path maxIndex)
          HmaxBounds HdepthBounds HmaxBounds HdepthNe).
        rewrite PathSign_self in HsignEq.
        rewrite (OperandValueF_neg_var n vsat (- vertex) HnPos (ltac:(pose proof HvertexRange; lia))
          (ltac:(pose proof HvertexRange; intro Hb; lia))).
        replace (- (- vertex)) with vertex by ring.
        rewrite HvertexVsatDepth.
        replace (- (PathSign (NegationsAlong expressions path depth)
          (NegationsAlong expressions path maxIndex) * 1)) with
          (- PathSign (NegationsAlong expressions path depth)
          (NegationsAlong expressions path maxIndex)) by ring.
        rewrite HsignEq.
        ring.
      +         assert (HdepthSame : NegationsAlong expressions path depth =
            NegationsAlong expressions path maxIndex) by
          (exact (mod2_add0_eq (NegationsAlong expressions path maxIndex)
            (NegationsAlong expressions path depth) HmaxBounds HdepthBounds Hsucc)).
        assert (HsignEq := PathSign_pos_mul_eq
          (NegationsAlong expressions path maxIndex)
          (NegationsAlong expressions path depth)
          (NegationsAlong expressions path maxIndex)
          HmaxBounds HdepthBounds HmaxBounds HdepthSame).
        rewrite (OperandValueF_pos_var n vsat vertex HnPos (ltac:(pose proof HvertexRange; lia))
          (ltac:(pose proof HvertexRange; intro Hb; lia))).
        rewrite HvertexVsatDepth.
        rewrite HsignEq.
        rewrite PathSign_self.
        ring. }
  assert (HOperandPartialMax : OperandValueF n vsat (partialExpr maxNode) = 1).
  { assert (HmaxUnprocessedInner : maxNode <= maxNode /\ maxNode <= n) by (split; lia).
    pose proof (HunprocessedEquiv maxNode HmaxUnprocessedInner) as Heq.
    rewrite <- Heq.
    exact HOperandOriginalMax. }
  assert (HmaxUnprocessed : maxNode <= maxNode /\ maxNode <= n) by (split; lia).
  assert (HtokenDomain : TokenInDomain n (partialExpr maxNode)).
  { apply HpartialBound. exact HmaxUnprocessed. }
  assert (HtokenAbove : TokenAboveStart n maxNode (partialExpr maxNode)).
  { apply HpartialAbove. exact HmaxUnprocessed. }
  assert (HresolvePartial : ResolveToken n maxNode (partialExpr maxNode) = n + 1).
  { unfold ResolveToken.
    destruct (partialExpr maxNode =? maxNode) eqn:Hself.
    - reflexivity.
    - rewrite Z.eqb_neq in Hself.
      destruct (partialExpr maxNode =? - maxNode) eqn:HnegSelf.
      + rewrite Z.eqb_eq in HnegSelf.
        assert (HnotNegConstLocal : - maxNode <> -(n + 1)) by (pose proof HmaxNodeRange'; intro Hb; lia).
        rewrite HnegSelf in HOperandPartialMax.
        rewrite (OperandValueF_neg_var n vsat (- maxNode) HnPos (ltac:(lia)) HnotNegConstLocal) in HOperandPartialMax.
        replace (- (- maxNode)) with maxNode in HOperandPartialMax by ring.
        rewrite HvsatMax in HOperandPartialMax. exfalso. lia.
      + rewrite Z.eqb_neq in HnegSelf.
        assert (HtokenPosConst : partialExpr maxNode = n + 1).
        { destruct (Z.eq_dec (partialExpr maxNode) 0) as [Hzero | HnotZero].
          - rewrite Hzero in HOperandPartialMax. rewrite OperandValueF_const_zero in HOperandPartialMax. lia.
          - destruct (Z.eq_dec (partialExpr maxNode) (n + 1)) as [HposConst | HnotPosConst].
            + exact HposConst.
            + destruct (Z.eq_dec (partialExpr maxNode) (-(n + 1))) as [HnegConst | HnotNegConst].
              * rewrite HnegConst in HOperandPartialMax. rewrite OperandValueF_const_neg in HOperandPartialMax by lia. lia.
              * destruct (Z_lt_dec (partialExpr maxNode) 0) as [Hnegative | HnotNegative].
                { assert (HaboveNeg := proj2 HtokenAbove Hnegative (ltac:(unfold TokenInDomain in HtokenDomain; lia))).
                  assert (HtargetGreater : maxNode < - partialExpr maxNode) by lia.
                  assert (HtargetUpper : - partialExpr maxNode <= n).
                  { unfold TokenInDomain in HtokenDomain. lia. }
                  rewrite (OperandValueF_neg_var n vsat (partialExpr maxNode) HnPos Hnegative HnotNegConst) in HOperandPartialMax.
                  assert (HtargetRange : maxNode < - partialExpr maxNode /\ - partialExpr maxNode <= n) by (split; lia).
                  assert (HtargetZero := HvsatAbove (-(partialExpr maxNode)) HtargetRange).
                  rewrite HtargetZero in HOperandPartialMax. lia. }
                { assert (HtokenPositive : 0 < partialExpr maxNode) by lia.
                  assert (HabovePos := proj1 HtokenAbove HtokenPositive (ltac:(unfold TokenInDomain in HtokenDomain; lia))).
                  assert (HtargetUpper : partialExpr maxNode <= n).
                  { unfold TokenInDomain in HtokenDomain. lia. }
                  rewrite (OperandValueF_pos_var n vsat (partialExpr maxNode) HnPos HtokenPositive HnotPosConst) in HOperandPartialMax.
                  assert (HtargetGreater : maxNode < partialExpr maxNode) by lia.
                  assert (HtargetRange : maxNode < partialExpr maxNode /\ partialExpr maxNode <= n) by (split; lia).
                  assert (HtargetZero := HvsatAbove (partialExpr maxNode) HtargetRange).
                  rewrite HtargetZero in HOperandPartialMax. lia. } }
        exact HtokenPosConst. }
  assert (HnatTotalSplit : Z.to_nat n = (first + Z.to_nat (n - maxNode + 1))%nat).
  { apply Nat2Z.inj.
    rewrite Nat2Z.inj_add.
    rewrite HfirstNat.
    rewrite Z2Nat.id by lia.
    rewrite Z2Nat.id by lia.
    lia. }
  set (second := Z.to_nat (n - maxNode + 1)).
  assert (HsecondNat : second = S (Z.to_nat (n - maxNode))).
  { unfold second.
    apply Nat2Z.inj.
    rewrite Nat2Z.inj_succ.
    rewrite Z2Nat.id by lia.
    rewrite Z2Nat.id by lia.
    lia. }
  assert (HfinalRule : SolvedRules n expressions maxNode = n + 1).
  { unfold SolvedRules.
    change (snd (EliminateFunction n (Z.to_nat n) 1 original ZeroFunction) maxNode = n + 1).
    set (full := EliminateFunction n (Z.to_nat n) 1 original ZeroFunction).
    change (snd full maxNode = n + 1).
    assert (HcurrentAfterFirst : 1 + Z.of_nat first = maxNode) by lia.
    assert (HfullNat : full = EliminateFunction n (first + second) 1 original ZeroFunction).
    { unfold full. rewrite HnatTotalSplit. reflexivity. }
    pose proof (EliminateFunction_split first second n 1 original ZeroFunction) as Hsplit.
    rewrite Hsplit in HfullNat.
    rewrite HcurrentAfterFirst in HfullNat.
    rewrite HsecondNat in HfullNat.
    rewrite HfullNat.
    fold partial.
    assert (HpartialPair : partial = (partialExpr, partialRules)) by
      (unfold partialExpr, partialRules; apply surjective_pairing).
    rewrite HpartialPair.
    simpl.
    change ((snd (EliminateFunction n (S (Z.to_nat (n - maxNode))) maxNode
      partialExpr partialRules)) maxNode = n + 1).
    pose proof (EliminateFunction_rule_current (Z.to_nat (n - maxNode)) n maxNode
      partialExpr partialRules) as HruleAt.
    exact (eq_trans HruleAt HresolvePartial). }
  assert (HcanonicalMax : CanonicalFunction n expressions maxNode = 1).
  { unfold CanonicalFunction.
    apply BackRangeFunction_rule_const_pos with
      (remaining := Z.to_nat n) (variableCount := n) (low := 1)
      (rules := SolvedRules n expressions) (values := ZeroFunction)
      (index := maxNode).
    - exact HnPos.
    - split.
      + exact (proj1 HmaxNodeRange').
      + assert (HnatN : Z.of_nat (Z.to_nat n) = n) by (apply Z2Nat.id; lia).
        lia.
    - exact HfinalRule. }
  intro HforcedVertex.
  set (canonicalF := CanonicalFunction n expressions).
  set (canonicalL := ListFromFunction n canonicalF).
  assert (HcanonicalFixed : ExpressionFixedPoint n expressions canonicalL) by
    (unfold canonicalL, canonicalF; apply CanonicalValues_fixed; [exact Hn | exact Hbounds]).
  assert (HcanonicalMaxList : Znth maxNode canonicalL 0 = 1).
  { unfold canonicalL.
    assert (HmaxListIndex : 0 <= maxNode < n + 1) by lia.
    rewrite (ListFromFunction_znth n canonicalF maxNode 0 (ltac:(lia)) HmaxListIndex).
    unfold canonicalF. exact HcanonicalMax. }
  assert (HvertexZero := HforcedVertex canonicalL HcanonicalFixed).
  pose proof (CurrentDependencyWalk_value_var n start vertex depth parity expressions states path
    canonicalL HwalkCopy HvertexRange Hdepth HcanonicalFixed maxIndex HmaxIndexRange) as Hrelation.
  rewrite HmaxPath in Hrelation.
  rewrite HvertexZero in Hrelation.
  rewrite HcanonicalMaxList in Hrelation.
  pose proof (PathSign_mul_zero (NegationsAlong expressions path maxIndex) parity 1
    (ltac:(rewrite Hrelation; ring))) as Hbad.
  lia.
Qed.
