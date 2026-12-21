Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.Strings.String.
Require Import Stdlib.Strings.Ascii.
Require Import Stdlib.Lists.List.
Require Import Corelib.Classes.RelationClasses.
Require Import Corelib.Classes.Morphisms.
Require Import Stdlib.micromega.Psatz.
Require Import Stdlib.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.LLM_bench.NOIP.y2013.P1969 Require Import p1969_goal.

Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2013.P1969.p1969_lib.
Local Open Scope sac.


(* Fast path for generated conjunctions. Leaf solver is supplied by the proof.
   No normalization or unbounded search; use ordinary tactics for other shapes. *)
Ltac qcp_fast_parts leaf :=
  lazymatch goal with
  | |- _ |-- ?A && ?B => apply _derivable1_andp_intros; qcp_fast_parts leaf
  | |- _ |-- “ _ ” => apply dump_spatial_left; leaf
  | _ => cancel
  end.

(* Bound exploratory solvers locally; timeout leaves the obligation unproved. *)
Ltac qcp_try_arith := first [assumption | reflexivity | timeout 2 lia | timeout 3 nia].

Lemma p1969_zleb_false_lt (a b : Z) : (a <=? b) = false -> b < a.
Proof.
  intro H.
  apply Z.leb_gt in H.
  exact H.
Qed.

Ltac qcp_bool_z :=
  repeat lazymatch goal with
  | H : (?a <=? ?b) = true |- _ => apply Z.leb_le in H
  | H : (?a <=? ?b) = false |- _ => apply Z.leb_gt in H
  | H : (?a =? ?b) = true |- _ => apply Z.eqb_eq in H
  | H : (?a =? ?b) = false |- _ => apply Z.eqb_neq in H
  end.

Lemma p1969_legal_fst_nonneg (values : list Z) (operations : list (Z * Z)) :
  p1969_plan values operations ->
  Forall (fun operation => 0 <= fst operation) operations.
Proof.
  intro Hplan.
  destruct Hplan as [Hlegal _].
  induction Hlegal as [| operation operations Hoperation Hoperations IH].
  - constructor.
  - constructor; [destruct Hoperation as [[Hfst _] _]; exact Hfst | exact IH].
Qed.

Lemma p1969_cover_zero_count (operations : list (Z * Z)) :
  Forall (fun operation => 0 <= fst operation /\ snd operation >= fst operation) operations ->
  Datatypes.length (filter (p1969_covers 0) operations) =
  Datatypes.length (filter (fun operation => fst operation =? 0) operations).
Proof.
  induction operations as [| operation operations IH]; intro Hlegal.
  - reflexivity.
  - inversion Hlegal as [| operation' operations' Hoperation Hoperations]; subst.
    destruct operation as [left right].
    destruct Hoperation as [Hleft Hright].
    unfold p1969_covers in *; simpl in *.
    specialize (IH Hoperations).
    destruct (left <=? 0) eqn:Hleft0;
    destruct (0 <=? right) eqn:Hright0;
    destruct (left =? 0) eqn:Hstart; simpl; qcp_bool_z; lia.
Qed.

Lemma p1969_cover_step_count_bound (operations : list (Z * Z)) (index : Z) :
  0 < index ->
  Forall (fun operation =>
    0 <= fst operation /\ snd operation >= fst operation) operations ->
  Nat.le (Datatypes.length (filter (p1969_covers index) operations))
    (Nat.add (Datatypes.length (filter (p1969_covers (index - 1)) operations))
      (Datatypes.length (filter (fun operation => fst operation =? index) operations))).
Proof.
  induction operations as [| operation operations IH]; intros Hindex Hlegal.
  - simpl. lia.
  - inversion Hlegal as [| operation' operations' Hoperation Hoperations]; subst.
    destruct operation as [left right].
    destruct Hoperation as [Hleft Hright].
    unfold p1969_covers in *; simpl in *.
    specialize (IH Hindex Hoperations).
    destruct (left <=? index) eqn:Hli;
    destruct (index <=? right) eqn:Hir;
    destruct (left <=? index - 1) eqn:Hlp;
    destruct (index - 1 <=? right) eqn:Hpr;
    destruct (left =? index) eqn:Hstart; simpl; qcp_bool_z; lia.
Qed.

Lemma p1969_start_succ_count (operations : list (Z * Z)) (index : Z) :
  Datatypes.length (filter (fun operation => fst operation <=? index + 1) operations) =
  Nat.add (Datatypes.length (filter (fun operation => fst operation <=? index) operations))
    (Datatypes.length (filter (fun operation => fst operation =? index + 1) operations)).
Proof.
  induction operations as [| operation operations IH].
  - reflexivity.
  - destruct operation as [left right]; simpl.
    destruct (left <=? index) eqn:Hold;
    destruct (left =? index + 1) eqn:Hnew;
    destruct (left <=? index + 1) eqn:Hsucc; simpl; qcp_bool_z; lia.
Qed.

Lemma p1969_start_before_zero_empty (operations : list (Z * Z)) :
  Forall (fun operation => 0 <= fst operation) operations ->
  Datatypes.length (filter (fun operation => fst operation <=? -1) operations) = Nat.zero.
Proof.
  induction operations as [| operation operations IH]; intro Hlegal.
  - reflexivity.
  - inversion Hlegal as [| operation' operations' Hoperation Hoperations]; subst.
    destruct operation as [left right]; simpl in Hoperation.
    specialize (IH Hoperations).
    simpl.
    destruct (left <=? -1) eqn:Hbefore.
    { exfalso. qcp_bool_z. lia. }
    { exact IH. }
Qed.

Lemma p1969_previous_pred (values : list Z) (index : Z) :
  0 < index ->
  p1969_previous values index = Znth (index - 1) values 0.
Proof.
  intro Hpositive.
  unfold p1969_previous, Znth, p1969_height.
  assert (Hneq : index <> 0) by lia.
  rewrite <- Z.eqb_neq in Hneq.
  rewrite Hneq.
  reflexivity.
Qed.

Lemma p1969_plan_legal_weak (values : list Z) (operations : list (Z * Z)) :
  p1969_plan values operations ->
  Forall (fun operation => 0 <= fst operation /\ snd operation >= fst operation) operations.
Proof.
  intro Hplan.
  destruct Hplan as [Hlegal _].
  induction Hlegal as [| operation operations Hoperation Hoperations IH].
  - constructor.
  - constructor.
    + destruct Hoperation as [[Hfst Hsnd] _]. split; [exact Hfst | lia].
    + exact IH.
Qed.

Lemma p1969_rise_le_start_count (values : list Z) (operations : list (Z * Z)) (index : Z) :
  p1969_plan values operations ->
  0 <= index < Z.of_nat (Datatypes.length values) ->
  Z.max 0 (Znth index values 0 - p1969_previous values index) <=
  Z.of_nat (Datatypes.length (filter (fun operation => fst operation =? index) operations)).
Proof.
  intros Hplan Hindex.
  destruct Hplan as [Hlegal Hcover].
  assert (Hweak := p1969_plan_legal_weak values operations (conj Hlegal Hcover)).
  destruct Hindex as [Hnonneg Hlt].
  destruct (Z.eq_dec index 0) as [Hzero | Hpositive].
  - subst index.
    unfold p1969_previous, p1969_height, Znth in *; simpl.
    assert (Hcover0 := Hcover 0).
    simpl in Hcover0.
    assert (Hindex0 : 0 <= 0 < Z.of_nat (Datatypes.length values)) by lia.
    specialize (Hcover0 Hindex0).
    assert (Hcount := p1969_cover_zero_count operations Hweak).
    rewrite Hcover0, Hcount.
    lia.
  - assert (Hgt : 0 < index) by lia.
    rewrite p1969_previous_pred by exact Hgt.
    unfold Znth, p1969_height in *.
    assert (Hcoveri := Hcover index).
    assert (Hcoverprev := Hcover (index - 1)).
    specialize (Hcoveri (conj Hnonneg Hlt)).
    assert (Hindexprev : 0 <= index - 1 < Z.of_nat (Datatypes.length values)) by lia.
    specialize (Hcoverprev Hindexprev).
    assert (HcountNat := p1969_cover_step_count_bound operations index Hgt Hweak).
    rewrite Hcoveri, Hcoverprev.
    assert (HcountZ :
      Z.of_nat (Datatypes.length (filter (p1969_covers index) operations)) <=
      Z.of_nat (Datatypes.length (filter (p1969_covers (index - 1)) operations)) +
      Z.of_nat (Datatypes.length (filter (fun operation => fst operation =? index) operations))) by
      lia.
    lia.
Qed.

Lemma p1969_start_before_length_all (values : list Z) (operations : list (Z * Z)) :
  p1969_plan values operations ->
  Datatypes.length (filter (fun operation => fst operation <=? Z.of_nat (Datatypes.length values) - 1) operations) =
  Datatypes.length operations.
Proof.
  intro Hplan.
  destruct Hplan as [Hlegal _].
  induction Hlegal as [| operation operations Hoperation Hoperations IH].
  - reflexivity.
  - destruct operation as [left right].
    destruct Hoperation as [[Hleft Hsnd] Hright].
    simpl in *.
    destruct (left <=? Z.of_nat (Datatypes.length values) - 1) eqn:Hbefore.
    + simpl. rewrite IH. reflexivity.
    + simpl. exfalso. qcp_bool_z. lia.
Qed.

Lemma p1969_previous_succ (values : list Z) (index : Z) :
  0 <= index -> Znth index values 0 = p1969_previous values (index + 1).
Proof.
  intros.
  unfold Znth, p1969_previous, p1969_height.
  assert (Hneq : index + 1 <> 0) by lia.
  rewrite <- Z.eqb_neq in Hneq.
  rewrite Hneq.
  f_equal.
  lia.
Qed.

Lemma p1969_previous_of_nat_succ (values : list Z) (n : nat) :
  p1969_previous values (Z.of_nat (S n)) = nth n values 0.
Proof.
  unfold p1969_previous, p1969_height.
  assert (Hneq : Z.of_nat (S n) <> 0) by
    (rewrite Nat2Z.inj_succ; pose proof (Nat2Z.is_nonneg n); lia).
  rewrite <- Z.eqb_neq in Hneq.
  rewrite Hneq.
  replace (Z.of_nat (S n) - 1) with (Z.of_nat n) by
    (rewrite Nat2Z.inj_succ; lia).
  rewrite Nat2Z.id.
  reflexivity.
Qed.

Lemma p1969_previous_length_cons (height : Z) (values : list Z) :
  p1969_previous (height :: values) (Z.of_nat (Datatypes.length (height :: values))) =
  match values with
  | nil => height
  | cons next rest => p1969_previous (next :: rest) (Z.of_nat (Datatypes.length (next :: rest)))
  end.
Proof.
  destruct values as [| next values].
  - simpl. reflexivity.
  - assert (Hs : Z.of_nat (Datatypes.length (height :: next :: values)) =
                 Z.of_nat (Datatypes.length (next :: values)) + 1) by
      (simpl; repeat rewrite Nat2Z.inj_succ; lia).
    rewrite Hs.
    rewrite <- (p1969_previous_succ (height :: next :: values)
                  (Z.of_nat (Datatypes.length (next :: values)))
                  (Nat2Z.is_nonneg _)).
    change (Znth (Z.of_nat (Datatypes.length (next :: values)))
              (height :: next :: values) 0 =
            p1969_previous (next :: values) (Z.of_nat (S (Datatypes.length values)))).
    rewrite p1969_previous_of_nat_succ.
    unfold Znth, p1969_height.
    rewrite Nat2Z.id.
    simpl. reflexivity.
Qed.

Lemma p1969_firstn_succ_in_bounds (values : list Z) (n : nat) (default : Z) :
  (n < Datatypes.length values)%nat ->
  firstn (S n) values = firstn n values ++ (nth n values default :: nil).
Proof.
  revert values.
  induction n as [| n IH]; intros values Hbound; destruct values as [| height values].
  - simpl in Hbound. lia.
  - simpl. reflexivity.
  - simpl in Hbound. lia.
  - simpl. f_equal. apply IH. simpl in Hbound. lia.
Qed.

Lemma p1969_rises_from_app_singleton (values : list Z) (previous : Z) (height : Z) :
  p1969_rises_from previous (values ++ height :: nil) =
  p1969_rises_from previous values +
    Z.max 0 (height -
      match values with
      | nil => previous
      | cons _ _ => p1969_previous values (Z.of_nat (Datatypes.length values))
      end).
Proof.
  revert previous.
  induction values as [| first values IH]; intros previous.
  - simpl. lia.
  - simpl.
    rewrite IH.
    rewrite p1969_previous_length_cons.
    destruct values as [| next rest].
    + simpl. lia.
    + simpl. lia.
Qed.

Lemma p1969_previous_full_app (values : list Z) (height : Z) :
  p1969_previous (values ++ height :: nil)
    (Z.of_nat (Datatypes.length (values ++ height :: nil))) = height.
Proof.
  induction values as [| first values IH].
  - simpl. reflexivity.
  - simpl.
    rewrite p1969_previous_length_cons.
    destruct values as [| next values].
    + simpl. reflexivity.
    + simpl. apply IH.
Qed.

Lemma p1969_prefix_cost_succ (values : list Z) (index : Z) :
  0 <= index ->
  index < Z.of_nat (Datatypes.length values) ->
  p1969_prefix_cost values (index + 1) =
  p1969_prefix_cost values index +
    Z.max 0 (Znth index values 0 - p1969_previous values index).
Proof.
  intros Hnonneg Hin.
  unfold p1969_prefix_cost.
  assert (Hsucc : Z.to_nat (index + 1) = S (Z.to_nat index)) by
    (rewrite Z2Nat.inj_add by lia; simpl; rewrite Nat.add_1_r; reflexivity).
  assert (Hnat : (Z.to_nat index < Datatypes.length values)%nat) by
    (assert (Hnat' : (Z.to_nat index <
                      Z.to_nat (Z.of_nat (Datatypes.length values)))%nat) by
       (apply -> Z2Nat.inj_lt; try exact Hin; try exact Hnonneg;
        try apply Nat2Z.is_nonneg; try exact Hnonneg;
        try apply Nat2Z.is_nonneg);
     rewrite Nat2Z.id in Hnat'; exact Hnat').
  rewrite Hsucc.
  rewrite p1969_firstn_succ_in_bounds with (default := 0) by exact Hnat.
  rewrite p1969_rises_from_app_singleton.
  assert (Hidx : Z.of_nat (Z.to_nat index) = index) by
    (rewrite Z2Nat.id; lia).
  destruct (Z.to_nat index) as [| prefix_length] eqn:Hn.
  - simpl in Hidx. subst index.
    unfold Znth, p1969_height, p1969_previous.
    simpl. reflexivity.
  - simpl in Hidx.
    assert (Hindex : index = Z.of_nat (S prefix_length)) by lia.
    subst index.
    assert (HnatS : (S prefix_length < Datatypes.length values)%nat) by exact Hnat.
    rewrite Hindex.
    rewrite p1969_previous_of_nat_succ.
    unfold Znth, p1969_height.
    rewrite Nat2Z.id.
    assert (Hprevprefix :
      match firstn (S prefix_length) values with
      | nil => 0
      | cons first rest =>
          p1969_previous (firstn (S prefix_length) values)
            (Z.of_nat (Datatypes.length (firstn (S prefix_length) values)))
      end = nth prefix_length values 0).
    {
      rewrite p1969_firstn_succ_in_bounds with (default := 0) by lia.
      destruct (firstn prefix_length values ++ nth prefix_length values 0 :: nil)
        as [| first rest] eqn:Happ.
      - apply f_equal with (f := @Datatypes.length Z) in Happ.
        rewrite length_app in Happ. simpl in Happ. lia.
      - rewrite <- Happ.
        rewrite p1969_previous_full_app.
        reflexivity.
    }
    rewrite Hprevprefix.
    reflexivity.
Qed.

Lemma p1969_prefix_cost_le_starts_before (values : list Z) (operations : list (Z * Z)) :
  p1969_plan values operations ->
  forall n : nat, (n <= Datatypes.length values)%nat ->
  p1969_prefix_cost values (Z.of_nat n) <=
  Z.of_nat (Datatypes.length
    (filter (fun operation => fst operation <=? Z.of_nat n - 1) operations)).
Proof.
  intros Hplan n.
  assert (HplanCopy := Hplan).
  induction n as [| n IH]; intro Hbound.
  - unfold p1969_prefix_cost; simpl.
    assert (Hempty := p1969_start_before_zero_empty operations (p1969_legal_fst_nonneg values operations HplanCopy)).
    rewrite Hempty. lia.
  - assert (Hnle : (n <= Datatypes.length values)%nat) by lia.
    assert (Hnlt : (n < Datatypes.length values)%nat) by lia.
    specialize (IH Hnle).
    assert (HlenZ : Z.of_nat n < Z.of_nat (Datatypes.length values)) by
      (apply Nat2Z.inj_lt; exact Hnlt).
    replace (Z.of_nat (S n) - 1) with (Z.of_nat n) by
      (rewrite Nat2Z.inj_succ; lia).
    replace (Z.of_nat (S n)) with (Z.of_nat n + 1) by
      (rewrite Nat2Z.inj_succ; lia).
    rewrite (p1969_prefix_cost_succ values (Z.of_nat n) (Nat2Z.is_nonneg n) HlenZ).
    assert (Hrise := p1969_rise_le_start_count values operations (Z.of_nat n) HplanCopy
      (conj (Nat2Z.is_nonneg n) HlenZ)).
    assert (Hpartition := p1969_start_succ_count operations (Z.of_nat n - 1)).
    replace ((Z.of_nat n - 1) + 1) with (Z.of_nat n) in Hpartition by lia.
    rewrite Hpartition.
    rewrite Nat2Z.inj_add.
    lia.
Qed.

Lemma p1969_prefix_cost_le_plan (values : list Z) (operations : list (Z * Z)) :
  p1969_plan values operations ->
  p1969_prefix_cost values (Z.of_nat (Datatypes.length values)) <=
  Z.of_nat (Datatypes.length operations).
Proof.
  intro Hplan.
  assert (Hbefore := p1969_prefix_cost_le_starts_before values operations Hplan
    (Datatypes.length values) (le_n _)).
  assert (Hall := p1969_start_before_length_all values operations Hplan).
  rewrite Hall in Hbefore.
  exact Hbefore.
Qed.

Fixpoint p1969_repeat_start (count : nat) (start : Z) : list Z :=
  match count with
  | O => nil
  | S rest => start :: p1969_repeat_start rest start
  end.

Definition p1969_prev_list (values : list Z) : Z :=
  match values with
  | nil => 0
  | _ :: _ => p1969_previous values (Z.of_nat (Datatypes.length values))
  end.

Definition p1969_materialize (processed : list Z) (active : list Z) : list (Z * Z) :=
  map (fun start => (start, Z.of_nat (Datatypes.length processed) - 1)) active.

Fixpoint p1969_build_go (processed remaining : list Z)
    (closed : list (Z * Z)) (active : list Z) : list (Z * Z) :=
  match remaining with
  | nil => closed ++ p1969_materialize processed active
  | height :: rest =>
      let index := Z.of_nat (Datatypes.length processed) in
      let previous := Z.of_nat (Datatypes.length active) in
      if previous <=? height then
        p1969_build_go (processed ++ height :: nil) rest closed
          (active ++ p1969_repeat_start (Z.to_nat (height - previous)) index)
      else
        let remove := Z.to_nat (previous - height) in
        p1969_build_go (processed ++ height :: nil) rest
          (closed ++ map (fun start => (start, index - 1)) (firstn remove active))
          (skipn remove active)
  end.

Definition p1969_build_plan (values : list Z) : list (Z * Z) :=
  p1969_build_go nil values nil nil.

Lemma p1969_repeat_start_length (count : nat) (start : Z) :
  Datatypes.length (p1969_repeat_start count start) = count.
Proof.
  induction count as [| count IH]; simpl; auto.
Qed.

Lemma p1969_materialize_length (processed active : list Z) :
  Datatypes.length (p1969_materialize processed active) = Datatypes.length active.
Proof.
  unfold p1969_materialize; rewrite length_map; reflexivity.
Qed.

Lemma p1969_firstn_all (values : list Z) :
  firstn (Datatypes.length values) values = values.
Proof.
  induction values as [| height values IH]; simpl.
  - reflexivity.
  - f_equal. exact IH.
Qed.

Lemma p1969_prev_list_app_singleton (processed : list Z) (height : Z) :
  p1969_prev_list (processed ++ height :: nil) = height.
Proof.
  destruct processed as [| first processed].
  - simpl. reflexivity.
  - unfold p1969_prev_list.
    rewrite p1969_previous_full_app.
    reflexivity.
Qed.

Lemma p1969_height_of_nat (values : list Z) (n : nat) :
  p1969_height values (Z.of_nat n) = nth n values 0.
Proof.
  unfold p1969_height.
  rewrite Nat2Z.id.
  reflexivity.
Qed.

Lemma p1969_filter_all_true {A : Type} (predicate : A -> bool) (items : list A) :
  Forall (fun item => predicate item = true) items -> filter predicate items = items.
Proof.
  induction items as [| item items IH]; intro Hall.
  - reflexivity.
  - inversion Hall as [| item' items' Hitem Hitems]; subst.
    simpl. rewrite Hitem. f_equal. apply IH. exact Hitems.
Qed.

Lemma p1969_filter_all_false {A : Type} (predicate : A -> bool) (items : list A) :
  Forall (fun item => predicate item = false) items -> filter predicate items = nil.
Proof.
  induction items as [| item items IH]; intro Hall.
  - reflexivity.
  - inversion Hall as [| item' items' Hitem Hitems]; subst.
    simpl. rewrite Hitem. apply IH. exact Hitems.
Qed.

Lemma p1969_materialize_cover_before (processed active : list Z) (n : nat)
    (right : Z) :
  (n < Datatypes.length processed)%nat ->
  Z.of_nat n <= right ->
  Datatypes.length (filter (p1969_covers (Z.of_nat n))
    (map (fun start => (start, right)) active)) =
  Datatypes.length (filter (fun start => start <=? Z.of_nat n) active).
Proof.
  intros Hn Hright.
  induction active as [| start active IH]; simpl.
  - reflexivity.
  - unfold p1969_covers at 1; simpl.
    destruct (start <=? Z.of_nat n) eqn:Hstart; simpl.
    + assert (Hright' : Z.of_nat n <=? right = true) by (apply Z.leb_le; exact Hright).
      rewrite Hright'. simpl. rewrite IH. reflexivity.
    + rewrite IH. reflexivity.
Qed.

Lemma p1969_materialize_cover_current (processed active : list Z) :
  Forall (fun start => 0 <= start /\ start < Z.of_nat (Datatypes.length processed)) active ->
  Datatypes.length (filter (p1969_covers (Z.of_nat (Datatypes.length processed)))
    (p1969_materialize processed active)) = 0%nat.
Proof.
  intro Hactive.
  unfold p1969_materialize.
  assert (Hall : Forall (fun operation =>
      p1969_covers (Z.of_nat (Datatypes.length processed)) operation = false)
      (map (fun start => (start, Z.of_nat (Datatypes.length processed) - 1)) active)).
  { induction Hactive as [| start active Hstart Hactive IH].
    - constructor.
    - destruct Hstart as [Hstart0 Hstartlt].
      constructor.
      + unfold p1969_covers; simpl.
        assert (Hleft : start <=? Z.of_nat (Datatypes.length processed) = true)
          by (apply Z.leb_le; lia).
        assert (Hright : Z.of_nat (Datatypes.length processed) <=?
            Z.of_nat (Datatypes.length processed) - 1 = false)
          by (apply Z.leb_gt; lia).
        rewrite Hleft, Hright. reflexivity.
      + exact IH. }
  rewrite p1969_filter_all_false by exact Hall.
  reflexivity.
Qed.

Lemma p1969_materialize_cover_extend (processed active : list Z) :
  Forall (fun start => 0 <= start /\ start < Z.of_nat (Datatypes.length processed)) active ->
  Datatypes.length (filter (p1969_covers (Z.of_nat (Datatypes.length processed)))
    (map (fun start => (start, Z.of_nat (Datatypes.length processed))) active)) =
  Datatypes.length active.
Proof.
  intro Hactive.
  assert (Hall : Forall (fun operation =>
      p1969_covers (Z.of_nat (Datatypes.length processed)) operation = true)
      (map (fun start => (start, Z.of_nat (Datatypes.length processed))) active)).
  { induction Hactive as [| start active Hstart Hactive IH].
    - constructor.
    - destruct Hstart as [Hstart0 Hstartlt].
      constructor.
      + unfold p1969_covers; simpl.
        assert (Hleft : start <=? Z.of_nat (Datatypes.length processed) = true)
          by (apply Z.leb_le; lia).
        assert (Hright : Z.of_nat (Datatypes.length processed) <=?
            Z.of_nat (Datatypes.length processed) = true)
          by (apply Z.leb_le; lia).
        rewrite Hleft, Hright. reflexivity.
      + exact IH. }
  rewrite p1969_filter_all_true by exact Hall.
  rewrite length_map. reflexivity.
Qed.

Lemma p1969_repeat_cover_current (count : nat) (start : Z) :
  Datatypes.length (filter (p1969_covers start)
    (map (fun left => (left, start)) (p1969_repeat_start count start))) = count.
Proof.
  assert (Hall : Forall (fun operation => p1969_covers start operation = true)
      (map (fun left => (left, start)) (p1969_repeat_start count start))).
  { induction count as [| count IH].
    - constructor.
    - simpl. constructor.
      + unfold p1969_covers; simpl.
        apply andb_true_intro; split; apply Z.leb_le; lia.
      + exact IH. }
  rewrite p1969_filter_all_true by exact Hall.
  rewrite length_map, p1969_repeat_start_length. reflexivity.
Qed.

Lemma p1969_closed_cover_current_nil (closed : list (Z * Z)) (index : Z) :
  Forall (fun operation => 0 <= fst operation <= snd operation /\ snd operation < index) closed ->
  filter (p1969_covers index) closed = nil.
Proof.
  intro Hclosed.
  apply p1969_filter_all_false.
  induction Hclosed as [| operation closed Hoperation Hclosed IH].
  - constructor.
  - constructor.
    + destruct Hoperation as [[Hleft Hle] Hright].
      unfold p1969_covers.
      destruct (fst operation <=? index) eqn:HleftIndex.
      * assert (HindexRight : index <=? snd operation = false) by (apply Z.leb_gt; lia).
        rewrite HindexRight. reflexivity.
      * reflexivity.
    + exact IH.
Qed.

Definition p1969_go_legal (processed : list Z)
    (closed : list (Z * Z)) (active : list Z) : Prop :=
  Forall (fun operation =>
    0 <= fst operation <= snd operation /\
    snd operation < Z.of_nat (Datatypes.length processed)) closed /\
  Forall (fun start => 0 <= start /\
    start < Z.of_nat (Datatypes.length processed)) active.

Definition p1969_go_cover (processed : list Z)
    (closed : list (Z * Z)) (active : list Z) : Prop :=
  forall n : nat, (n < Datatypes.length processed)%nat ->
    nth n processed 0 =
    Z.of_nat (Datatypes.length (filter (p1969_covers (Z.of_nat n))
      (closed ++ p1969_materialize processed active))).

Definition p1969_go_state (processed : list Z)
    (closed : list (Z * Z)) (active : list Z) : Prop :=
  p1969_go_legal processed closed active /\
  Z.of_nat (Datatypes.length active) = p1969_prev_list processed /\
  p1969_go_cover processed closed active /\
  Z.of_nat (Datatypes.length closed + Datatypes.length active) =
    p1969_rises_from 0 processed.

Lemma p1969_go_state_closed (processed : list Z)
    (closed : list (Z * Z)) (active : list Z) :
  p1969_go_state processed closed active ->
  Forall (fun operation =>
    0 <= fst operation <= snd operation /\
    snd operation < Z.of_nat (Datatypes.length processed)) closed.
Proof.
  intro Hstate; destruct Hstate as [[Hclosed Hactive] _]; exact Hclosed.
Qed.

Lemma p1969_go_state_active (processed : list Z)
    (closed : list (Z * Z)) (active : list Z) :
  p1969_go_state processed closed active ->
  Forall (fun start => 0 <= start /\
    start < Z.of_nat (Datatypes.length processed)) active.
Proof.
  intro Hstate; destruct Hstate as [[Hclosed Hactive] _]; exact Hactive.
Qed.

Lemma p1969_go_state_previous (processed : list Z)
    (closed : list (Z * Z)) (active : list Z) :
  p1969_go_state processed closed active ->
  Z.of_nat (Datatypes.length active) = p1969_prev_list processed.
Proof.
  intro Hstate; destruct Hstate as [Hlegal [Hprevious Hrest]]; exact Hprevious.
Qed.

Lemma p1969_go_state_cover (processed : list Z)
    (closed : list (Z * Z)) (active : list Z) :
  p1969_go_state processed closed active -> p1969_go_cover processed closed active.
Proof.
  intro Hstate; destruct Hstate as [Hlegal [Hprevious [Hcover Hlength]]]; exact Hcover.
Qed.

Lemma p1969_go_state_length (processed : list Z)
    (closed : list (Z * Z)) (active : list Z) :
  p1969_go_state processed closed active ->
  Z.of_nat (Datatypes.length closed + Datatypes.length active) =
    p1969_rises_from 0 processed.
Proof.
  intro Hstate; destruct Hstate as [Hlegal [Hprevious [Hcover Hlength]]]; exact Hlength.
Qed.

Lemma p1969_active_forall_app_repeat (processed active : list Z) (height : Z) (count : nat) :
  Forall (fun start => 0 <= start /\
    start < Z.of_nat (Datatypes.length processed)) active ->
  Forall (fun start => 0 <= start /\
    start < Z.of_nat (Datatypes.length (processed ++ height :: nil))) active /\
  Forall (fun start => 0 <= start /\
    start < Z.of_nat (Datatypes.length (processed ++ height :: nil)))
      (p1969_repeat_start count (Z.of_nat (Datatypes.length processed))).
Proof.
  intro Hactive.
  assert (Hlen : Z.of_nat (Datatypes.length processed) <
      Z.of_nat (Datatypes.length (processed ++ height :: nil))) by
    (rewrite length_app; simpl; rewrite Nat2Z.inj_add; simpl; lia).
  split.
  - induction Hactive as [| start active Hstart Hactive IH]; constructor.
    + destruct Hstart as [Hstart0 Hstartlt]; split; lia.
    + exact IH.
  - induction count as [| count IH]; simpl; constructor.
    + split; [pose proof (Nat2Z.is_nonneg (Datatypes.length processed)); lia | exact Hlen].
    + exact IH.
Qed.

Lemma p1969_active_forall_app_strengthen (processed active : list Z) (height : Z) :
  Forall (fun start => 0 <= start /\
    start < Z.of_nat (Datatypes.length processed)) active ->
  Forall (fun start => 0 <= start /\
    start < Z.of_nat (Datatypes.length (processed ++ height :: nil))) active.
Proof.
  intro Hactive.
  assert (Hlen : Z.of_nat (Datatypes.length processed) <
      Z.of_nat (Datatypes.length (processed ++ height :: nil))) by
    (rewrite length_app; simpl; rewrite Nat2Z.inj_add; simpl; lia).
  induction Hactive as [| start active Hstart Hactive IH]; constructor.
  - destruct Hstart as [Hstart0 Hstartlt]; split; lia.
  - exact IH.
Qed.

Lemma p1969_active_forall_append (processed active extra : list Z) (height : Z) :
  Forall (fun start => 0 <= start /\
    start < Z.of_nat (Datatypes.length (processed ++ height :: nil))) active ->
  Forall (fun start => 0 <= start /\
    start < Z.of_nat (Datatypes.length (processed ++ height :: nil))) extra ->
  Forall (fun start => 0 <= start /\
    start < Z.of_nat (Datatypes.length (processed ++ height :: nil))) (active ++ extra).
Proof.
  intros Hactive Hextra.
  induction Hactive as [| start active Hstart Hactive IH].
  - exact Hextra.
  - constructor; [exact Hstart | exact IH].
Qed.

Lemma p1969_forall_skipn {A : Type} (predicate : A -> Prop) (count : nat) (items : list A) :
  Forall predicate items -> Forall predicate (skipn count items).
Proof.
  intro Hall.
  revert items Hall.
  induction count as [| count IH]; intros items Hall.
  - simpl. exact Hall.
  - destruct items as [| item items].
    + simpl. constructor.
    + inversion Hall as [| item' items' Hitem Hitems]; subst.
      simpl. apply IH. exact Hitems.
Qed.

Lemma p1969_forall_firstn {A : Type} (predicate : A -> Prop) (count : nat) (items : list A) :
  Forall predicate items -> Forall predicate (firstn count items).
Proof.
  intro Hall.
  revert items Hall.
  induction count as [| count IH]; intros items Hall.
  - simpl. constructor.
  - destruct items as [| item items].
    + simpl. constructor.
    + inversion Hall as [| item' items' Hitem Hitems]; subst.
      simpl. constructor.
      * exact Hitem.
      * apply IH. exact Hitems.
Qed.

Lemma p1969_forall_append {A : Type} (predicate : A -> Prop) (left right : list A) :
  Forall predicate left -> Forall predicate right -> Forall predicate (left ++ right).
Proof.
  intros Hleft Hright.
  induction Hleft as [| item left Hitem Hleft IH].
  - exact Hright.
  - constructor; [exact Hitem | exact IH].
Qed.

Lemma p1969_filter_app_length {A : Type} (predicate : A -> bool)
    (left right : list A) :
  Datatypes.length (filter predicate (left ++ right)) =
  (Datatypes.length (filter predicate left) +
   Datatypes.length (filter predicate right))%nat.
Proof.
  induction left as [| item left IH]; simpl.
  - reflexivity.
  - destruct (predicate item); simpl; [f_equal |]; exact IH.
Qed.

Lemma p1969_firstn_skipn_rejoin {A : Type} (count : nat) (items : list A) :
  firstn count items ++ skipn count items = items.
Proof.
  revert items.
  induction count as [| count IH]; intros items.
  - reflexivity.
  - destruct items as [| item items].
    + reflexivity.
    + simpl. f_equal. apply IH.
Qed.

Lemma p1969_skipn_length {A : Type} (count : nat) (items : list A) :
  Datatypes.length (skipn count items) = (Datatypes.length items - count)%nat.
Proof.
  revert items.
  induction count as [| count IH]; intros items.
  - destruct items; reflexivity.
  - destruct items as [| item items]; simpl.
    + reflexivity.
    + apply IH.
Qed.

Lemma p1969_nth_app_before (processed remaining : list Z) (n : nat) :
  (n < Datatypes.length processed)%nat ->
  nth n (processed ++ remaining) 0 = nth n processed 0.
Proof.
  intro Hn.
  revert processed Hn.
  induction n as [| n IH]; intros processed Hn.
  - destruct processed as [| height processed]; simpl in Hn; [lia | reflexivity].
  - destruct processed as [| height processed]; simpl in Hn; [lia |].
    simpl. apply IH. lia.
Qed.

Lemma p1969_nth_app_at (processed : list Z) (height : Z) (remaining : list Z) :
  nth (Datatypes.length processed) (processed ++ height :: remaining) 0 = height.
Proof.
  induction processed as [| first processed IH]; simpl.
  - reflexivity.
  - apply IH.
Qed.

Lemma p1969_repeat_cover_before (count : nat) (start right : Z) (n : nat) :
  Z.of_nat n < start ->
  Datatypes.length (filter (p1969_covers (Z.of_nat n))
    (map (fun left => (left, right)) (p1969_repeat_start count start))) = 0%nat.
Proof.
  intro Hbefore.
  assert (Hall : Forall (fun operation => p1969_covers (Z.of_nat n) operation = false)
      (map (fun left => (left, right)) (p1969_repeat_start count start))).
  { induction count as [| count IH].
    - constructor.
    - simpl. constructor.
      + unfold p1969_covers; simpl.
        destruct (start <=? Z.of_nat n) eqn:Hstart; simpl.
        * apply Z.leb_le in Hstart. lia.
        * reflexivity.
      + exact IH. }
  rewrite p1969_filter_all_false by exact Hall.
  reflexivity.
Qed.

Lemma p1969_nat_lt_succ_cases (n m : nat) :
  (n < S m)%nat -> (n < m)%nat \/ n = m.
Proof.
  revert m.
  induction n as [| n IH]; intros m H; destruct m as [| m].
  - right. reflexivity.
  - left. lia.
  - lia.
  - assert (H' : (n < S m)%nat) by lia.
    specialize (IH m H').
    destruct IH as [IH | IH].
    + left. lia.
    + right. lia.
Qed.

Lemma p1969_legal_closed_strengthen (processed : list Z) (closed : list (Z * Z))
    (height : Z) :
  Forall (fun operation =>
    0 <= fst operation <= snd operation /\
    snd operation < Z.of_nat (Datatypes.length processed)) closed ->
  Forall (fun operation =>
    0 <= fst operation <= snd operation /\
    snd operation < Z.of_nat (Datatypes.length (processed ++ height :: nil))) closed.
Proof.
  intro Hclosed.
  assert (Hlen : Z.of_nat (Datatypes.length processed) <
      Z.of_nat (Datatypes.length (processed ++ height :: nil))) by
    (rewrite length_app; simpl; rewrite Nat2Z.inj_add; simpl; lia).
  induction Hclosed as [| operation closed Hoperation Hclosed IH]; constructor.
  - destruct Hoperation as [[Hleft Hle] Hright]; split; lia.
  - exact IH.
Qed.

Lemma p1969_legal_close_append (processed : list Z)
    (closed : list (Z * Z)) (active : list Z) (count : nat) :
  p1969_go_legal processed closed active ->
  Forall (fun operation =>
    0 <= fst operation <= snd operation /\
    snd operation < Z.of_nat (Datatypes.length processed))
      (map (fun start => (start, Z.of_nat (Datatypes.length processed) - 1))
        (firstn count active)).
Proof.
  intro Hlegal.
  destruct Hlegal as [Hclosed Hactive].
  induction (p1969_forall_firstn
      (fun start => 0 <= start /\
        start < Z.of_nat (Datatypes.length processed)) count active Hactive)
    as [| start closing Hstart Hclosing IH].
  - constructor.
  - constructor.
    + destruct Hstart as [Hstart0 Hstartlt]. simpl. split; [split; lia | lia].
    + exact IH.
Qed.

Lemma p1969_legal_inc_step (processed : list Z) (closed : list (Z * Z))
    (active : list Z) (height : Z) :
  p1969_go_legal processed closed active ->
  p1969_go_legal (processed ++ height :: nil) closed
    (active ++ p1969_repeat_start
      (Z.to_nat (height - Z.of_nat (Datatypes.length active)))
      (Z.of_nat (Datatypes.length processed))).
Proof.
  intro Hlegal.
  destruct Hlegal as [Hclosed Hactive].
  split.
  - apply p1969_legal_closed_strengthen with (height := height). exact Hclosed.
  - assert (Happ := p1969_active_forall_app_repeat processed active height
      (Z.to_nat (height - Z.of_nat (Datatypes.length active))) Hactive).
    destruct Happ as [Hold Hnew].
    apply p1969_active_forall_append with (height := height);
      [exact Hold | exact Hnew].
Qed.

Lemma p1969_legal_dec_step (processed : list Z) (closed : list (Z * Z))
    (active : list Z) (height : Z) :
  p1969_go_legal processed closed active ->
  0 <= height ->
  height < Z.of_nat (Datatypes.length active) ->
  p1969_go_legal (processed ++ height :: nil)
    (closed ++ map (fun start =>
      (start, Z.of_nat (Datatypes.length processed) - 1))
      (firstn (Z.to_nat (Z.of_nat (Datatypes.length active) - height)) active))
    (skipn (Z.to_nat (Z.of_nat (Datatypes.length active) - height)) active).
Proof.
  intros Hlegal Hheight0 Hheightlt.
  destruct Hlegal as [Hclosed Hactive].
  assert (Hclosed' := p1969_legal_closed_strengthen processed closed height Hclosed).
  assert (Hnew := p1969_legal_close_append processed closed active
    (Z.to_nat (Z.of_nat (Datatypes.length active) - height)) (conj Hclosed Hactive)).
  assert (Hnew' := p1969_legal_closed_strengthen processed
    (map (fun start => (start, Z.of_nat (Datatypes.length processed) - 1))
      (firstn (Z.to_nat (Z.of_nat (Datatypes.length active) - height)) active))
    height Hnew).
  split.
  - apply p1969_forall_append; [exact Hclosed' | exact Hnew'].
  - apply p1969_active_forall_app_strengthen with (height := height).
    apply p1969_forall_skipn. exact Hactive.
Qed.

Lemma p1969_cover_inc_step (processed : list Z) (closed : list (Z * Z))
    (active : list Z) (height : Z) :
  p1969_go_state processed closed active ->
  Z.of_nat (Datatypes.length active) <= height ->
  p1969_go_cover (processed ++ height :: nil) closed
    (active ++ p1969_repeat_start
      (Z.to_nat (height - Z.of_nat (Datatypes.length active)))
      (Z.of_nat (Datatypes.length processed))).
Proof.
  intros Hstate Hle.
  assert (Hactive := p1969_go_state_active processed closed active Hstate).
  assert (Hclosed := p1969_go_state_closed processed closed active Hstate).
  assert (Hcover := p1969_go_state_cover processed closed active Hstate).
  unfold p1969_go_cover in Hcover.
  unfold p1969_go_cover.
  intros n Hn.
  assert (HlenSucc : Z.of_nat (Datatypes.length (processed ++ height :: nil)) =
      Z.of_nat (Datatypes.length processed) + 1) by
    (rewrite length_app; simpl; rewrite Nat2Z.inj_add; lia).
  assert (HlenNat : Datatypes.length (processed ++ height :: nil) =
      S (Datatypes.length processed)) by
    (rewrite length_app; simpl; lia).
  rewrite HlenNat in Hn.
  destruct (p1969_nat_lt_succ_cases n (Datatypes.length processed) Hn)
    as [Hold | Hcurrent].
  - rewrite p1969_nth_app_before by exact Hold.
    specialize (Hcover n Hold).
    assert (HnZ : Z.of_nat n < Z.of_nat (Datatypes.length processed)) by
      (apply Nat2Z.inj_lt; exact Hold).
    assert (HrightOld : Z.of_nat n <= Z.of_nat (Datatypes.length processed) - 1) by lia.
    assert (HrightNew : Z.of_nat n <= Z.of_nat (Datatypes.length processed)) by lia.
    assert (HoldActive := p1969_materialize_cover_before processed active n
      (Z.of_nat (Datatypes.length processed) - 1) Hold HrightOld).
    assert (HnewActive := p1969_materialize_cover_before processed active n
      (Z.of_nat (Datatypes.length processed)) Hold HrightNew).
    assert (Hrepeat := p1969_repeat_cover_before
      (Z.to_nat (height - Z.of_nat (Datatypes.length active)))
      (Z.of_nat (Datatypes.length processed))
      (Z.of_nat (Datatypes.length processed)) n HnZ).
    rewrite Hcover.
    apply f_equal.
    unfold p1969_materialize.
    rewrite HlenSucc.
    replace (Z.of_nat (Datatypes.length processed) + 1 - 1) with
      (Z.of_nat (Datatypes.length processed)) by lia.
    rewrite map_app.
    repeat rewrite p1969_filter_app_length.
    rewrite HoldActive, HnewActive, Hrepeat.
    lia.
  - subst n.
    rewrite p1969_nth_app_at.
    assert (HclosedNil := p1969_closed_cover_current_nil closed
      (Z.of_nat (Datatypes.length processed)) Hclosed).
    assert (HactiveCurrent := p1969_materialize_cover_extend processed active Hactive).
    assert (HrepeatCurrent := p1969_repeat_cover_current
      (Z.to_nat (height - Z.of_nat (Datatypes.length active)))
      (Z.of_nat (Datatypes.length processed))).
    unfold p1969_materialize.
    rewrite HlenSucc.
    replace (Z.of_nat (Datatypes.length processed) + 1 - 1) with
      (Z.of_nat (Datatypes.length processed)) by lia.
    rewrite map_app.
    repeat rewrite p1969_filter_app_length.
    rewrite HclosedNil, HactiveCurrent, HrepeatCurrent.
    repeat rewrite Nat2Z.inj_add.
    simpl.
    assert (Hznat : Z.of_nat (Z.to_nat
        (height - Z.of_nat (Datatypes.length active))) =
        height - Z.of_nat (Datatypes.length active)) by
      (rewrite Z2Nat.id; lia).
    rewrite Hznat.
    lia.
Qed.

Lemma p1969_cover_dec_step (processed : list Z) (closed : list (Z * Z))
    (active : list Z) (height : Z) :
  p1969_go_state processed closed active ->
  0 <= height ->
  height < Z.of_nat (Datatypes.length active) ->
  p1969_go_cover (processed ++ height :: nil)
    (closed ++ map (fun start =>
      (start, Z.of_nat (Datatypes.length processed) - 1))
      (firstn (Z.to_nat (Z.of_nat (Datatypes.length active) - height)) active))
    (skipn (Z.to_nat (Z.of_nat (Datatypes.length active) - height)) active).
Proof.
  intros Hstate Hheight0 Hheightlt.
  assert (Hactive := p1969_go_state_active processed closed active Hstate).
  assert (Hclosed := p1969_go_state_closed processed closed active Hstate).
  assert (Hcover := p1969_go_state_cover processed closed active Hstate).
  unfold p1969_go_cover in Hcover.
  unfold p1969_go_cover.
  set (remove := Z.to_nat (Z.of_nat (Datatypes.length active) - height)) in *.
  intros n Hn.
  assert (HlenSucc : Z.of_nat (Datatypes.length (processed ++ height :: nil)) =
      Z.of_nat (Datatypes.length processed) + 1) by
    (rewrite length_app; simpl; rewrite Nat2Z.inj_add; lia).
  assert (HlenNat : Datatypes.length (processed ++ height :: nil) =
      S (Datatypes.length processed)) by
    (rewrite length_app; simpl; lia).
  rewrite HlenNat in Hn.
  destruct (p1969_nat_lt_succ_cases n (Datatypes.length processed) Hn)
    as [Hold | Hcurrent].
  - rewrite p1969_nth_app_before by exact Hold.
    specialize (Hcover n Hold).
    assert (HnZ : Z.of_nat n < Z.of_nat (Datatypes.length processed)) by
      (apply Nat2Z.inj_lt; exact Hold).
    assert (HrightOld : Z.of_nat n <= Z.of_nat (Datatypes.length processed) - 1) by lia.
    assert (HrightNew : Z.of_nat n <= Z.of_nat (Datatypes.length processed)) by lia.
    assert (HactiveAllCount := p1969_materialize_cover_before processed active n
      (Z.of_nat (Datatypes.length processed) - 1) Hold HrightOld).
    assert (HclosingCount := p1969_materialize_cover_before processed (firstn remove active) n
      (Z.of_nat (Datatypes.length processed) - 1) Hold HrightOld).
    assert (HkeptOldCount := p1969_materialize_cover_before processed (skipn remove active) n
      (Z.of_nat (Datatypes.length processed) - 1) Hold HrightOld).
    assert (HkeptNewCount := p1969_materialize_cover_before processed (skipn remove active) n
      (Z.of_nat (Datatypes.length processed)) Hold HrightNew).
    assert (Hsplit : firstn remove active ++ skipn remove active = active) by
      apply p1969_firstn_skipn_rejoin.
    assert (HsplitCount :
      Nat.add
      (Datatypes.length (filter (fun start => start <=? Z.of_nat n) (firstn remove active)))
      (Datatypes.length (filter (fun start => start <=? Z.of_nat n) (skipn remove active))) =
      Datatypes.length (filter (fun start => start <=? Z.of_nat n) active)).
    { rewrite <- p1969_filter_app_length. rewrite Hsplit. reflexivity. }
    rewrite Hcover.
    apply f_equal.
    unfold p1969_materialize.
    rewrite HlenSucc.
    replace (Z.of_nat (Datatypes.length processed) + 1 - 1) with
      (Z.of_nat (Datatypes.length processed)) by lia.
    repeat rewrite p1969_filter_app_length.
    rewrite HactiveAllCount.
    rewrite <- HsplitCount.
    rewrite <- HclosingCount, <- HkeptOldCount, HkeptNewCount.
    lia.
  - subst n.
    rewrite p1969_nth_app_at.
    assert (HclosedNil := p1969_closed_cover_current_nil closed
      (Z.of_nat (Datatypes.length processed)) Hclosed).
    assert (HclosingNil := p1969_closed_cover_current_nil
      (map (fun start => (start, Z.of_nat (Datatypes.length processed) - 1))
        (firstn remove active))
      (Z.of_nat (Datatypes.length processed))
      (p1969_legal_close_append processed closed active remove
        (conj Hclosed Hactive))).
    assert (HkeptForall : Forall (fun start => 0 <= start /\
        start < Z.of_nat (Datatypes.length processed)) (skipn remove active)) by
      exact (p1969_forall_skipn
        (fun start => 0 <= start /\
          start < Z.of_nat (Datatypes.length processed)) remove active Hactive).
    assert (HkeptCurrent := p1969_materialize_cover_extend processed
      (skipn remove active) HkeptForall).
    assert (HremoveZ : Z.of_nat remove = Z.of_nat (Datatypes.length active) - height).
    { unfold remove. rewrite Z2Nat.id; lia. }
    assert (HremoveLe : (remove <= Datatypes.length active)%nat).
    { apply <- Nat2Z.inj_le. rewrite HremoveZ. lia. }
    assert (HlengthKeptZ : Z.of_nat (Datatypes.length (skipn remove active)) = height).
    { rewrite p1969_skipn_length.
      rewrite Nat2Z.inj_sub by exact HremoveLe.
      rewrite HremoveZ.
      lia. }
    unfold p1969_materialize.
    rewrite HlenSucc.
    replace (Z.of_nat (Datatypes.length processed) + 1 - 1) with
      (Z.of_nat (Datatypes.length processed)) by lia.
    repeat rewrite p1969_filter_app_length.
    rewrite HclosedNil, HclosingNil, HkeptCurrent.
    repeat rewrite Nat2Z.inj_add.
    simpl.
    symmetry. exact HlengthKeptZ.
Qed.

Lemma p1969_state_inc_step (processed : list Z) (closed : list (Z * Z))
    (active : list Z) (height : Z) :
  p1969_go_state processed closed active ->
  Z.of_nat (Datatypes.length active) <= height ->
  p1969_go_state (processed ++ height :: nil) closed
    (active ++ p1969_repeat_start
      (Z.to_nat (height - Z.of_nat (Datatypes.length active)))
      (Z.of_nat (Datatypes.length processed))).
Proof.
  intros Hstate Hle.
  assert (Hprevious := p1969_go_state_previous processed closed active Hstate).
  assert (Hlength := p1969_go_state_length processed closed active Hstate).
  assert (Hrises := p1969_rises_from_app_singleton processed 0 height).
  unfold p1969_prev_list in Hprevious.
  refine (conj _ (conj _ (conj _ _))).
  - apply p1969_legal_inc_step. exact (proj1 Hstate).
  - rewrite length_app, p1969_repeat_start_length.
    repeat rewrite Nat2Z.inj_add.
    rewrite p1969_prev_list_app_singleton.
    assert (Hznat : Z.of_nat (Z.to_nat
        (height - Z.of_nat (Datatypes.length active))) =
        height - Z.of_nat (Datatypes.length active)) by
      (rewrite Z2Nat.id; lia).
    repeat rewrite Nat2Z.inj_add.
    rewrite Hznat.
    lia.
  - apply p1969_cover_inc_step; exact Hstate || exact Hle.
  - rewrite length_app, p1969_repeat_start_length.
    assert (Hznat : Z.of_nat (Z.to_nat
        (height - Z.of_nat (Datatypes.length active))) =
        height - Z.of_nat (Datatypes.length active)) by
      (rewrite Z2Nat.id; lia).
    repeat rewrite Nat2Z.inj_add.
    assert (HlengthSplit : Z.of_nat (Datatypes.length closed) +
        Z.of_nat (Datatypes.length active) = p1969_rises_from 0 processed) by
      (rewrite <- Nat2Z.inj_add; exact Hlength).
    rewrite Hrises.
    rewrite <- Hprevious.
    rewrite Hznat.
    lia.
Qed.

Lemma p1969_state_dec_step (processed : list Z) (closed : list (Z * Z))
    (active : list Z) (height : Z) :
  p1969_go_state processed closed active ->
  0 <= height ->
  height < Z.of_nat (Datatypes.length active) ->
  p1969_go_state (processed ++ height :: nil)
    (closed ++ map (fun start =>
      (start, Z.of_nat (Datatypes.length processed) - 1))
      (firstn (Z.to_nat (Z.of_nat (Datatypes.length active) - height)) active))
    (skipn (Z.to_nat (Z.of_nat (Datatypes.length active) - height)) active).
Proof.
  intros Hstate Hheight0 Hheightlt.
  set (remove := Z.to_nat (Z.of_nat (Datatypes.length active) - height)) in *.
  assert (Hprevious := p1969_go_state_previous processed closed active Hstate).
  assert (Hlength := p1969_go_state_length processed closed active Hstate).
  assert (Hrises := p1969_rises_from_app_singleton processed 0 height).
  unfold p1969_prev_list in Hprevious.
  assert (HremoveZ : Z.of_nat remove = Z.of_nat (Datatypes.length active) - height).
  { unfold remove. rewrite Z2Nat.id; lia. }
  assert (HremoveLe : (remove <= Datatypes.length active)%nat).
  { apply <- Nat2Z.inj_le. rewrite HremoveZ. lia. }
  refine (conj _ (conj _ (conj _ _))).
  - apply p1969_legal_dec_step; [exact (proj1 Hstate) | exact Hheight0 | exact Hheightlt].
  - rewrite p1969_skipn_length, p1969_prev_list_app_singleton.
    rewrite Nat2Z.inj_sub by exact HremoveLe.
    rewrite HremoveZ.
    lia.
  - apply p1969_cover_dec_step; [exact Hstate | exact Hheight0 | exact Hheightlt].
  - rewrite length_app, length_map.
    rewrite length_firstn.
    assert (Hmin : Nat.min remove (Datatypes.length active) = remove) by
      (apply Nat.min_l; exact HremoveLe).
    rewrite Hmin, p1969_skipn_length.
    repeat rewrite Nat2Z.inj_add.
    assert (HlengthSplit : Z.of_nat (Datatypes.length closed) +
        Z.of_nat (Datatypes.length active) = p1969_rises_from 0 processed) by
      (rewrite <- Nat2Z.inj_add; exact Hlength).
    rewrite Hrises.
    rewrite <- Hprevious.
    assert (HsubZ : Z.of_nat (Datatypes.length active - remove) =
        Z.of_nat (Datatypes.length active) - Z.of_nat remove) by
      (rewrite Nat2Z.inj_sub; lia).
    rewrite HremoveZ, HsubZ.
    lia.
Qed.

Lemma p1969_materialize_legal (processed : list Z)
    (closed : list (Z * Z)) (active : list Z) :
  p1969_go_legal processed closed active ->
  Forall (fun operation =>
    0 <= fst operation <= snd operation /\
    snd operation < Z.of_nat (Datatypes.length processed))
    (closed ++ p1969_materialize processed active).
Proof.
  intro Hlegal.
  destruct Hlegal as [Hclosed Hactive].
  apply p1969_forall_append.
  - exact Hclosed.
  - unfold p1969_materialize.
    induction Hactive as [| start active Hstart Hactive IH].
    + constructor.
    + destruct Hstart as [Hstart0 Hstartlt].
      constructor.
      * simpl. split; [split; lia | lia].
      * exact IH.
Qed.

Lemma p1969_append_singleton_cons (processed : list Z) (height : Z)
    (remaining : list Z) :
  (processed ++ height :: nil) ++ remaining = processed ++ height :: remaining.
Proof.
  induction processed as [| first processed IH]; simpl.
  - reflexivity.
  - f_equal. exact IH.
Qed.

Lemma p1969_build_go_correct :
  forall remaining processed closed active,
  Forall (fun height => 0 <= height <= 10000) processed ->
  Forall (fun height => 0 <= height <= 10000) remaining ->
  p1969_go_state processed closed active ->
  Forall (fun operation =>
    0 <= fst operation <= snd operation /\
    snd operation < Z.of_nat (Datatypes.length (processed ++ remaining)))
    (p1969_build_go processed remaining closed active) /\
  (forall n : nat, (n < Datatypes.length (processed ++ remaining))%nat ->
    nth n (processed ++ remaining) 0 =
    Z.of_nat (Datatypes.length (filter (p1969_covers (Z.of_nat n))
      (p1969_build_go processed remaining closed active)))) /\
  Z.of_nat (Datatypes.length (p1969_build_go processed remaining closed active)) =
    p1969_rises_from 0 (processed ++ remaining).
Proof.
  induction remaining as [| height remaining IH];
    intros processed closed active Hprocessed Hremaining Hstate; simpl.
  - refine (conj _ (conj _ _)).
    + rewrite app_nil_r. apply p1969_materialize_legal. exact (proj1 Hstate).
    + intros n Hn.
      rewrite app_nil_r in Hn.
      assert (Hcover := p1969_go_state_cover processed closed active Hstate).
      unfold p1969_go_cover in Hcover.
      specialize (Hcover n Hn).
      rewrite app_nil_r.
      exact Hcover.
    + rewrite app_nil_r.
      rewrite length_app, p1969_materialize_length.
      apply p1969_go_state_length. exact Hstate.
  - inversion Hremaining as [| height' remaining' Hheight HremainingTail]; subst.
    assert (Hprocessed' : Forall (fun height => 0 <= height <= 10000)
        (processed ++ height :: nil)).
    { apply p1969_forall_append.
      - exact Hprocessed.
      - constructor; [exact Hheight | constructor]. }
    assert (Happend := p1969_append_singleton_cons processed height remaining).
    rewrite <- Happend.
    destruct (Z.of_nat (Datatypes.length active) <=? height) eqn:Hbranch.
    + apply IH.
      * exact Hprocessed'.
      * exact HremainingTail.
      * apply p1969_state_inc_step.
        -- exact Hstate.
        -- apply Z.leb_le in Hbranch. exact Hbranch.
    + apply IH.
      * exact Hprocessed'.
      * exact HremainingTail.
      * apply p1969_state_dec_step.
        -- exact Hstate.
        -- destruct Hheight as [Hheight0 HheightUpper]. exact Hheight0.
        -- apply Z.leb_gt in Hbranch. exact Hbranch.
Qed.

Lemma p1969_input_forall (width : Z) (values : list Z) :
  p1969_input width values -> Forall (fun height => 0 <= height <= 10000) values.
Proof.
  intro Hinput.
  destruct Hinput as [Hwidth [Hlength Hbound]].
  assert (Hnat : forall n : nat, (n < Datatypes.length values)%nat ->
      0 <= nth n values 0 <= 10000).
  { intros n Hn.
    assert (HnZ : Z.of_nat n < width) by
      (apply Nat2Z.inj_lt in Hn; lia).
    specialize (Hbound (Z.of_nat n) (conj (Nat2Z.is_nonneg n) HnZ)).
    unfold p1969_height in Hbound.
    rewrite Nat2Z.id in Hbound.
    exact Hbound. }
  assert (Hforall : forall items : list Z,
      (forall n : nat, (n < Datatypes.length items)%nat -> 0 <= nth n items 0 <= 10000) ->
      Forall (fun height => 0 <= height <= 10000) items).
  { intro items.
    induction items as [| height items IH]; intro HboundItems.
    - constructor.
    - constructor.
      + specialize (HboundItems 0%nat). simpl in HboundItems. apply HboundItems. lia.
      + apply IH.
        intros n Hn.
        specialize (HboundItems (S n)).
        simpl in HboundItems.
        apply HboundItems. lia. }
  apply Hforall. exact Hnat.
Qed.

Lemma p1969_build_plan_correct (values : list Z) :
  Forall (fun height => 0 <= height <= 10000) values ->
  p1969_plan values (p1969_build_plan values) /\
  Z.of_nat (Datatypes.length (p1969_build_plan values)) =
    p1969_prefix_cost values (Z.of_nat (Datatypes.length values)).
Proof.
  intro Hvalues.
  assert (Hinitial : p1969_go_state nil nil nil).
  { unfold p1969_go_state, p1969_go_legal, p1969_prev_list, p1969_go_cover,
      p1969_prefix_cost, p1969_rises_from.
    refine (conj _ (conj _ (conj _ _))).
    - split; constructor.
    - reflexivity.
    - intros n Hn. inversion Hn.
    - reflexivity. }
  assert (Hgo := p1969_build_go_correct values nil nil nil
    (Forall_nil _) Hvalues Hinitial).
  simpl in Hgo.
  destruct Hgo as [Hlegal [Hcover Hlength]].
  refine (conj _ _).
  - unfold p1969_plan.
    refine (conj _ _).
    + exact Hlegal.
    + intros index Hindex.
      assert (HindexNat : (Z.to_nat index < Datatypes.length values)%nat).
      { apply <- Nat2Z.inj_lt.
        rewrite Z2Nat.id by exact (proj1 Hindex).
        exact (proj2 Hindex). }
      specialize (Hcover (Z.to_nat index) HindexNat).
      assert (Hznat : Z.of_nat (Z.to_nat index) = index) by
        (rewrite Z2Nat.id; lia).
      rewrite Hznat in Hcover.
      unfold p1969_height.
      exact Hcover.
  - unfold p1969_prefix_cost.
    rewrite Nat2Z.id.
    rewrite p1969_firstn_all.
    exact Hlength.
Qed.

Lemma p1969_spec_prefix_cost (values : list Z) :
  Forall (fun height => 0 <= height <= 10000) values ->
  p1969_spec values (p1969_prefix_cost values (Z.of_nat (Datatypes.length values))).
Proof.
  intro Hvalues.
  assert (Hplan := p1969_build_plan_correct values Hvalues).
  destruct Hplan as [Hplan Hlength].
  unfold p1969_spec.
  refine (conj _ _).
  - exists (p1969_build_plan values).
    exact (conj Hplan Hlength).
  - intros operations Hoperations.
    apply p1969_prefix_cost_le_plan.
    exact Hoperations.
Qed.

Lemma proof_of_minimum_build_operations_safety_wit_4 : minimum_build_operations_safety_wit_4.
Proof.
  unfold minimum_build_operations_safety_wit_4.
  left.
  intros.
  unfold p1969_input in PreH3.
  unfold p1969_height in PreH3.
  unfold Znth in *.
  destruct PreH3 as [_ [_ Hinput]].
  assert (Hupper : nth (Z.to_nat index) values 0 <= 10000) by
    (apply Hinput; lia).
  qcp_fast_parts qcp_try_arith.
Qed.

Lemma proof_of_minimum_build_operations_entail_wit_1 : minimum_build_operations_entail_wit_1.
Proof.
  unfold minimum_build_operations_entail_wit_1.
  left.
  intros.
  unfold p1969_input in PreH1.
  unfold p1969_previous, p1969_prefix_cost, p1969_rises_from.
  simpl.
  qcp_fast_parts qcp_try_arith.
Qed.

Lemma proof_of_minimum_build_operations_entail_wit_2_1 : minimum_build_operations_entail_wit_2_1.
Proof.
  unfold minimum_build_operations_entail_wit_2_1.
  left.
  intros.
  assert (Hinput_bounds := PreH3).
  unfold p1969_input in Hinput_bounds.
  destruct Hinput_bounds as [Hwidth_low [Hwidth_len Hinput_bounds]].
  assert (Hpair : 0 <= Znth index values 0 <= 10000) by
    (unfold Znth, p1969_height; apply Hinput_bounds; lia).
  destruct Hpair as [Hlower Hupper].
  assert (Hlen : index < Z.of_nat (Datatypes.length values)) by lia.
  assert (Hprevious : Znth index values 0 =
      p1969_previous values (index + 1)) by
    (apply p1969_previous_succ; lia).
  assert (Hcost : p1969_prefix_cost values (index + 1) =
      p1969_prefix_cost values index +
        (Znth index values 0 - previous_height)) by
    (rewrite p1969_prefix_cost_succ by assumption;
     assert (Hmax : Z.max 0 (Znth index values 0 - p1969_previous values index) =
                    Znth index values 0 - previous_height) by
       (rewrite PreH8; apply Z.max_r; lia);
     rewrite Hmax; reflexivity).
  qcp_fast_parts qcp_try_arith.
Qed.

Lemma proof_of_minimum_build_operations_entail_wit_2_2 : minimum_build_operations_entail_wit_2_2.
Proof.
  unfold minimum_build_operations_entail_wit_2_2.
  left.
  intros.
  assert (Hinput_bounds := PreH3).
  unfold p1969_input in Hinput_bounds.
  destruct Hinput_bounds as [Hwidth_low [Hwidth_len Hinput_bounds]].
  assert (Hpair : 0 <= Znth index values 0 <= 10000) by
    (unfold Znth, p1969_height; apply Hinput_bounds; lia).
  destruct Hpair as [Hlower Hupper].
  assert (Hlen : index < Z.of_nat (Datatypes.length values)) by lia.
  assert (Hprevious : Znth index values 0 =
      p1969_previous values (index + 1)) by
    (apply p1969_previous_succ; lia).
  assert (Hcost : operations = p1969_prefix_cost values (index + 1)) by
    (rewrite p1969_prefix_cost_succ by assumption;
     assert (Hmax : Z.max 0 (Znth index values 0 - p1969_previous values index) = 0) by
       (rewrite <- PreH8; apply Z.max_l; lia);
     rewrite Hmax, PreH11; lia).
  qcp_fast_parts qcp_try_arith.
Qed.

Lemma proof_of_minimum_build_operations_return_wit_1 : minimum_build_operations_return_wit_1.
Proof.
  unfold minimum_build_operations_return_wit_1.
  right.
  intros.
  assert (Hindex : index = width) by lia.
  assert (Hcost : operations = p1969_prefix_cost values width) by congruence.
  assert (Hvalues := p1969_input_forall width values PreH2).
  assert (Hlength : Z.of_nat (Datatypes.length values) = width).
  { unfold p1969_input in PreH2.
    destruct PreH2 as [HwidthRange [HlengthValue Hbounds]]. exact HlengthValue. }
  assert (Hspec0 := p1969_spec_prefix_cost values Hvalues).
  rewrite Hlength in Hspec0.
  rewrite <- Hcost in Hspec0.
  assert (Hupper : operations <= 1000000000) by
    (subst index; nia).
  qcp_fast_parts qcp_try_arith.
  entailer!.
Qed.

Module CheckedAutomaticObligations.

Lemma proof_of_minimum_build_operations_safety_wit_1 : minimum_build_operations_safety_wit_1.
Proof.
  unfold minimum_build_operations_safety_wit_1.
  intros.
  qcp_fast_parts qcp_try_arith.
Qed.

Lemma proof_of_minimum_build_operations_safety_wit_2 : minimum_build_operations_safety_wit_2.
Proof.
  unfold minimum_build_operations_safety_wit_2.
  intros.
  qcp_fast_parts qcp_try_arith.
Qed.

Lemma proof_of_minimum_build_operations_safety_wit_3 : minimum_build_operations_safety_wit_3.
Proof.
  unfold minimum_build_operations_safety_wit_3.
  intros.
  qcp_fast_parts qcp_try_arith.
Qed.

Lemma proof_of_minimum_build_operations_safety_wit_5 : minimum_build_operations_safety_wit_5.
Proof.
  unfold minimum_build_operations_safety_wit_5.
  intros.
  assert (HinputBounds := PreH3).
  unfold p1969_input in HinputBounds.
  destruct HinputBounds as [HwidthRange [HlengthValue HinputBounds]].
  assert (Hcurrent : 0 <= Znth index values 0 <= 10000) by
    (unfold Znth, p1969_height; apply HinputBounds; lia).
  qcp_fast_parts qcp_try_arith.
Qed.

Lemma proof_of_minimum_build_operations_safety_wit_6 : minimum_build_operations_safety_wit_6.
Proof.
  unfold minimum_build_operations_safety_wit_6.
  intros.
  qcp_fast_parts qcp_try_arith.
Qed.

Lemma proof_of_minimum_build_operations_safety_wit_7 : minimum_build_operations_safety_wit_7.
Proof.
  unfold minimum_build_operations_safety_wit_7.
  intros.
  unfold Znth.
  qcp_fast_parts qcp_try_arith.
Qed.

Lemma proof_of_minimum_build_operations_safety_wit_8 : minimum_build_operations_safety_wit_8.
Proof.
  unfold minimum_build_operations_safety_wit_8.
  intros.
  qcp_fast_parts qcp_try_arith.
Qed.

Lemma proof_of_minimum_build_operations_safety_wit_9 : minimum_build_operations_safety_wit_9.
Proof.
  unfold minimum_build_operations_safety_wit_9.
  intros.
  qcp_fast_parts qcp_try_arith.
Qed.

Lemma proof_of_minimum_build_operations_partial_solve_wit_1 : minimum_build_operations_partial_solve_wit_1.
Proof.
  unfold minimum_build_operations_partial_solve_wit_1.
  intros.
  qcp_fast_parts qcp_try_arith.
  assert (HinputBounds := PreH2).
  unfold p1969_input in HinputBounds.
  destruct HinputBounds as [HwidthRange [HlengthValue HinputBounds]].
  sep_apply_l_atomic
    (IntArray.full_split_to_missing_i heights index width values 0).
  - apply dump_spatial_left. lia.
  - cancel.
Qed.

End CheckedAutomaticObligations.
