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
From SimpleC.EE.LLM_bench.NOIP.y2011.P1003 Require Import p1003_goal.

Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2011.P1003.p1003_lib.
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

Lemma rectangle_covers_of_bounds :
  forall left bottom width height x y,
    left <= x -> x <= left + width -> bottom <= y -> y <= bottom + height ->
    RectangleCovers left bottom width height x y.
Proof.
  unfold RectangleCovers; intros; split; split; assumption.
Qed.

Lemma rectangle_covers_not_of_upper_y :
  forall left bottom width height x y,
    y > bottom + height -> ~ RectangleCovers left bottom width height x y.
Proof.
  unfold RectangleCovers; intros left bottom width height x y above covers.
  destruct covers as [_ [_ y_upper]].
  lia.
Qed.

Lemma rectangle_covers_not_of_lower_y :
  forall left bottom width height x y,
    y < bottom -> ~ RectangleCovers left bottom width height x y.
Proof.
  unfold RectangleCovers; intros left bottom width height x y below covers.
  destruct covers as [_ [y_lower _]].
  lia.
Qed.

Lemma rectangle_covers_not_of_upper_x :
  forall left bottom width height x y,
    x > left + width -> ~ RectangleCovers left bottom width height x y.
Proof.
  unfold RectangleCovers; intros left bottom width height x y rightward covers.
  destruct covers as [[_ x_upper] _].
  lia.
Qed.

Lemma rectangle_covers_not_of_lower_x :
  forall left bottom width height x y,
    x < left -> ~ RectangleCovers left bottom width height x y.
Proof.
  unfold RectangleCovers; intros left bottom width height x y leftward covers.
  destruct covers as [[x_lower _] _].
  lia.
Qed.

Lemma uncovered_suffix_empty :
  forall left bottom width height x y,
    UncoveredSuffix left bottom width height (Zlength left) x y.
Proof.
  unfold UncoveredSuffix; intros left bottom width height x y index bounds.
  lia.
Qed.

Lemma uncovered_suffix_cons :
  forall left bottom width height start x y,
    UncoveredSuffix left bottom width height start x y ->
    ~ CarpetCovers left bottom width height (start - 1) x y ->
    UncoveredSuffix left bottom width height (start - 1) x y.
Proof.
  unfold UncoveredSuffix; intros left bottom width height start x y suffix newest index bounds.
  assert (index = start - 1 \/ start <= index)%Z by lia.
  destruct H as [equal | older].
  - subst index; exact newest.
  - apply suffix; lia.
Qed.

Lemma uncovered_suffix_from_zero :
  forall left bottom width height index x y,
    index <= 0 -> 0 <= index ->
    UncoveredSuffix left bottom width height index x y ->
    UncoveredSuffix left bottom width height 0 x y.
Proof.
  unfold UncoveredSuffix; intros left bottom width height index x y nonpos nonneg suffix position bounds.
  assert (index = 0)%Z by lia.
  subst index.
  apply suffix; exact bounds.
Qed.

Lemma top_carpet_none :
  forall left bottom width height x y,
    UncoveredSuffix left bottom width height 0 x y ->
    TopCarpet left bottom width height x y (-1).
Proof.
  unfold TopCarpet; intros; left; split; [reflexivity | assumption].
Qed.

Lemma top_carpet_found :
  forall left bottom width height x y answer,
    1 <= answer ->
    answer <= Zlength left ->
    CarpetCovers left bottom width height (answer - 1) x y ->
    UncoveredSuffix left bottom width height answer x y ->
    TopCarpet left bottom width height x y answer.
Proof.
  unfold TopCarpet; intros; right.
  split; [split; assumption | split; assumption].
Qed.

Lemma proof_of_rectangle_covers_return_wit_1 : rectangle_covers_return_wit_1.
Proof.
  unfold rectangle_covers_return_wit_1; right; intros.
  entailer!.
  apply rectangle_covers_of_bounds; qcp_try_arith.
Qed.

Lemma proof_of_rectangle_covers_return_wit_2 : rectangle_covers_return_wit_2.
Proof.
  unfold rectangle_covers_return_wit_2; right; intros.
  entailer!.
  apply rectangle_covers_not_of_upper_y; qcp_try_arith.
Qed.

Lemma proof_of_rectangle_covers_return_wit_3 : rectangle_covers_return_wit_3.
Proof.
  unfold rectangle_covers_return_wit_3; right; intros.
  entailer!.
  apply rectangle_covers_not_of_lower_y; qcp_try_arith.
Qed.

Lemma proof_of_rectangle_covers_return_wit_4 : rectangle_covers_return_wit_4.
Proof.
  unfold rectangle_covers_return_wit_4; right; intros.
  entailer!.
  apply rectangle_covers_not_of_upper_x; qcp_try_arith.
Qed.

Lemma proof_of_rectangle_covers_return_wit_5 : rectangle_covers_return_wit_5.
Proof.
  unfold rectangle_covers_return_wit_5; right; intros.
  entailer!.
  apply rectangle_covers_not_of_lower_x; qcp_try_arith.
Qed.

Lemma proof_of_top_carpet_entail_wit_1 : top_carpet_entail_wit_1.
Proof.
  unfold top_carpet_entail_wit_1; right; intros.
  entailer!.
  unfold UncoveredSuffix; intros index bounds.
  lia.
Qed.

Lemma proof_of_top_carpet_entail_wit_2 : top_carpet_entail_wit_2.
Proof.
  unfold top_carpet_entail_wit_2; right; intros.
  entailer!.
  unfold CarpetCovers.
  apply uncovered_suffix_cons; assumption.
Qed.

Lemma proof_of_top_carpet_return_wit_1 : top_carpet_return_wit_1.
Proof.
  unfold top_carpet_return_wit_1; right; intros.
  entailer!.
  apply top_carpet_none.
  apply uncovered_suffix_from_zero with index; assumption.
Qed.

Lemma proof_of_top_carpet_return_wit_2 : top_carpet_return_wit_2.
Proof.
  unfold top_carpet_return_wit_2; right; intros.
  entailer!.
  replace ((index - 1) + 1) with index by lia.
  apply top_carpet_found.
  - qcp_try_arith.
  - rewrite PreH9; qcp_try_arith.
  - unfold CarpetCovers; assumption.
  - assumption.
Qed.

Lemma proof_of_top_carpet_partial_solve_wit_5_pure : top_carpet_partial_solve_wit_5_pure.
Proof.
  unfold top_carpet_partial_solve_wit_5_pure; left; intros.
  entailer!.
  all: first
    [ assert (0 <= Znth (index - 1) height_values 0 <= 100000) by (apply PreH13; lia); lia
    | assert (0 <= Znth (index - 1) width_values 0 <= 100000) by (apply PreH12; lia); lia
    | assert (0 <= Znth (index - 1) bottom_values 0 <= 100000) by (apply PreH11; lia); lia
    | assert (0 <= Znth (index - 1) left_values 0 <= 100000) by (apply PreH10; lia); lia ].
Qed.

Module CheckedAutomaticObligations.

Lemma proof_of_rectangle_covers_safety_wit_1 : rectangle_covers_safety_wit_1.
Proof.
  unfold rectangle_covers_safety_wit_1; intros.
  entailer!.
  all: qcp_try_arith.
Qed.

Lemma proof_of_rectangle_covers_safety_wit_2 : rectangle_covers_safety_wit_2.
Proof.
  unfold rectangle_covers_safety_wit_2; intros.
  entailer!.
  all: qcp_try_arith.
Qed.

Lemma proof_of_rectangle_covers_safety_wit_3 : rectangle_covers_safety_wit_3.
Proof.
  unfold rectangle_covers_safety_wit_3; intros.
  entailer!.
  all: qcp_try_arith.
Qed.

Lemma proof_of_rectangle_covers_safety_wit_4 : rectangle_covers_safety_wit_4.
Proof.
  unfold rectangle_covers_safety_wit_4; intros.
  entailer!.
  all: qcp_try_arith.
Qed.

Lemma proof_of_rectangle_covers_safety_wit_5 : rectangle_covers_safety_wit_5.
Proof.
  unfold rectangle_covers_safety_wit_5; intros.
  entailer!.
  all: qcp_try_arith.
Qed.

Lemma proof_of_rectangle_covers_safety_wit_6 : rectangle_covers_safety_wit_6.
Proof.
  unfold rectangle_covers_safety_wit_6; intros.
  entailer!.
  all: qcp_try_arith.
Qed.

Lemma proof_of_rectangle_covers_safety_wit_7 : rectangle_covers_safety_wit_7.
Proof.
  unfold rectangle_covers_safety_wit_7; intros.
  entailer!.
  all: qcp_try_arith.
Qed.

Lemma proof_of_top_carpet_safety_wit_1 : top_carpet_safety_wit_1.
Proof.
  unfold top_carpet_safety_wit_1; intros.
  entailer!.
  all: qcp_try_arith.
Qed.

Lemma proof_of_top_carpet_safety_wit_2 : top_carpet_safety_wit_2.
Proof.
  unfold top_carpet_safety_wit_2; intros.
  entailer!.
  all: qcp_try_arith.
Qed.

Lemma proof_of_top_carpet_safety_wit_3 : top_carpet_safety_wit_3.
Proof.
  unfold top_carpet_safety_wit_3; intros.
  entailer!.
  all: qcp_try_arith.
Qed.

Lemma proof_of_top_carpet_safety_wit_4 : top_carpet_safety_wit_4.
Proof.
  unfold top_carpet_safety_wit_4; intros.
  entailer!.
  all: qcp_try_arith.
Qed.

Lemma proof_of_top_carpet_safety_wit_5 : top_carpet_safety_wit_5.
Proof.
  unfold top_carpet_safety_wit_5; intros.
  entailer!.
  all: qcp_try_arith.
Qed.

Lemma proof_of_top_carpet_safety_wit_6 : top_carpet_safety_wit_6.
Proof.
  unfold top_carpet_safety_wit_6; intros.
  entailer!.
  all: qcp_try_arith.
Qed.

Lemma proof_of_top_carpet_safety_wit_7 : top_carpet_safety_wit_7.
Proof.
  unfold top_carpet_safety_wit_7; intros.
  entailer!.
  all: qcp_try_arith.
Qed.

Lemma proof_of_top_carpet_safety_wit_8 : top_carpet_safety_wit_8.
Proof.
  unfold top_carpet_safety_wit_8; intros.
  entailer!.
  all: qcp_try_arith.
Qed.

Lemma proof_of_top_carpet_safety_wit_9 : top_carpet_safety_wit_9.
Proof.
  unfold top_carpet_safety_wit_9; intros.
  entailer!.
  all: qcp_try_arith.
Qed.

Lemma proof_of_top_carpet_safety_wit_10 : top_carpet_safety_wit_10.
Proof.
  unfold top_carpet_safety_wit_10; intros.
  entailer!.
  all: qcp_try_arith.
Qed.

Lemma proof_of_top_carpet_safety_wit_11 : top_carpet_safety_wit_11.
Proof.
  unfold top_carpet_safety_wit_11; intros.
  entailer!.
  all: qcp_try_arith.
Qed.

Lemma proof_of_top_carpet_partial_solve_wit_1 : top_carpet_partial_solve_wit_1.
Proof.
  unfold top_carpet_partial_solve_wit_1; intros.
  sep_apply (IntArray.full_split_to_missing_i left (index - 1) count left_values 0); [ | qcp_try_arith].
  entailer!.
  all: try assumption; qcp_try_arith.
Qed.

Lemma proof_of_top_carpet_partial_solve_wit_2 : top_carpet_partial_solve_wit_2.
Proof.
  unfold top_carpet_partial_solve_wit_2; intros.
  sep_apply (IntArray.full_split_to_missing_i bottom (index - 1) count bottom_values 0); [ | qcp_try_arith].
  entailer!.
  all: try assumption; qcp_try_arith.
Qed.

Lemma proof_of_top_carpet_partial_solve_wit_3 : top_carpet_partial_solve_wit_3.
Proof.
  unfold top_carpet_partial_solve_wit_3; intros.
  sep_apply (IntArray.full_split_to_missing_i width (index - 1) count width_values 0); [ | qcp_try_arith].
  entailer!.
  all: try assumption; qcp_try_arith.
Qed.

Lemma proof_of_top_carpet_partial_solve_wit_4 : top_carpet_partial_solve_wit_4.
Proof.
  unfold top_carpet_partial_solve_wit_4; intros.
  sep_apply (IntArray.full_split_to_missing_i height (index - 1) count height_values 0); [ | qcp_try_arith].
  entailer!.
  all: try assumption; qcp_try_arith.
Qed.

Lemma proof_of_top_carpet_partial_solve_wit_5 : top_carpet_partial_solve_wit_5.
Proof.
  unfold top_carpet_partial_solve_wit_5; intros _.
  unfold top_carpet_partial_solve_wit_5_aux; intros.
  entailer!.
  all: first
    [ assumption
    | qcp_try_arith
    | assert (0 <= Znth (index - 1) height_values 0 <= 100000) by (apply PreH13; lia); lia
    | assert (0 <= Znth (index - 1) width_values 0 <= 100000) by (apply PreH12; lia); lia
    | assert (0 <= Znth (index - 1) bottom_values 0 <= 100000) by (apply PreH11; lia); lia
    | assert (0 <= Znth (index - 1) left_values 0 <= 100000) by (apply PreH10; lia); lia ].
Qed.

End CheckedAutomaticObligations.
