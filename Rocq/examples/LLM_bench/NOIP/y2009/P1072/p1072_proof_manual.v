Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.ZArith.Zquot.
Require Import Stdlib.ZArith.Znumtheory.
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
From SimpleC.EE.LLM_bench.NOIP.y2009.P1072 Require Import p1072_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2009.P1072.p1072_lib.
Local Open Scope sac.


Ltac qcp_unfold :=
  repeat match goal with
  | H : p1072_pre ?a0 ?a1 ?b0 ?b1 |- _ =>
      let H' := fresh "Hpre" in
      pose proof (p1072_pre_bounds a0 a1 b0 b1 H) as H';
      clear H; rename H' into H
  end.

Ltac qcp_pre_leaf :=
  first [ solve [assumption | reflexivity] | idtac ];
  qcp_unfold;
  repeat match goal with
  | H : 1 <= ?a0 /\ ?a0 <= 2000000000 /\
        1 <= ?a1 /\ ?a1 <= 2000000000 /\
        1 <= ?b0 /\ ?b0 <= 2000000000 /\
        1 <= ?b1 /\ ?b1 <= 2000000000 /\
        ?a0 mod ?a1 = 0 /\ ?b1 mod ?b0 = 0 |- _ =>
      destruct H as [? [? [? [? [? [? [? [? [? ?]]]]]]]]]
  end;
  first [ assumption | reflexivity | int_auto | timeout 2 lia | timeout 3 nia
        | left; int_auto | right; int_auto ].

Ltac qcp_intros :=
  repeat lazymatch goal with
  | |- forall (_ : Z), _ => intro
  | |- forall (_ : ?P), _ =>
      lazymatch P with
      | ?a = ?b => intro
      | ?a <> ?b => intro
      | ?a <= ?b => intro
      | ?a < ?b => intro
      | ?a >= ?b => intro
      | ?a > ?b => intro
      | p1072_pre ?a ?b ?c ?d => intro
      | ?A \/ ?B => intro
      | ?A /\ ?B => intro
      | _ => fail
      end
  end.

Ltac qcp_leaf :=
  qcp_pre_leaf.

Ltac qcp_split_all :=
  lazymatch goal with
  | |- _ |-- (?A && ?B) =>
      apply _derivable1_andp_intros; [qcp_split_all | qcp_split_all]
  | _ => idtac
  end.

Ltac qcp_simple_entail :=
  aggressive_pre_process;
  first
  [ solve [apply dump_spatial_left; qcp_leaf]
  | solve [qcp_leaf]
  | solve [cancel]
  | solve [eapply derivable1_andp_elim2] ].

Ltac qcp_goal_apply H :=
  first
  [ solve [apply dump_spatial_left; eapply H; eassumption]
  | solve [eapply H; eassumption]
  | solve [dump_pre_spatial; eapply H; eassumption] ].

Ltac qcp_join_goals :=
  first
  [ solve [cancel]
  | solve [eapply derivable1_andp_elim2]
  | solve [dump_pre_spatial; cancel]
  | solve [dump_pre_spatial; qcp_leaf]
  | solve [qcp_leaf] ].

Lemma proof_of_positive_gcd_entail_wit_2_split_goal_1 : positive_gcd_entail_wit_2_split_goal_1.
Proof.
  unfold positive_gcd_entail_wit_2_split_goal_1.
  intros rp lp l r Hne Hlpos Hlmax Hrnonneg Hrmax Hinv Hlppos Hlpmax Hrppos Hrpmax.
  pose proof (Z.gcd_rem l r Hne) as Hgr.
  rewrite (Z.gcd_comm (Z.rem l r) r) in Hgr.
  rewrite (Z.gcd_comm r l) in Hgr.
  rewrite Hgr. exact Hinv.
Qed.

Lemma proof_of_positive_gcd_entail_wit_2_split_goal_2 : positive_gcd_entail_wit_2_split_goal_2.
Proof.
  unfold positive_gcd_entail_wit_2_split_goal_2.
  intros rp lp l r Hne Hlpos Hlmax Hrnonneg Hrmax Hinv Hlppos Hlpmax Hrppos Hrpmax.
  apply Z.le_trans with l.
  - apply Z.rem_le; lia.
  - lia.
Qed.

Lemma proof_of_positive_gcd_entail_wit_2_split_goal_3 : positive_gcd_entail_wit_2_split_goal_3.
Proof.
  unfold positive_gcd_entail_wit_2_split_goal_3.
  intros rp lp l r Hne Hlpos Hlmax Hrnonneg Hrmax Hinv Hlppos Hlpmax Hrppos Hrpmax.
  pose proof (Z.rem_bound_pos_pos l r (ltac:(lia)) (ltac:(lia))) as Hb.
  lia.
Qed.

Lemma proof_of_positive_gcd_entail_wit_2 : positive_gcd_entail_wit_2.
Proof.
  right.
  qcp_intros.
  qcp_split_all.
  all: first
  [ qcp_goal_apply proof_of_positive_gcd_entail_wit_2_split_goal_1
  | qcp_goal_apply proof_of_positive_gcd_entail_wit_2_split_goal_2
  | qcp_goal_apply proof_of_positive_gcd_entail_wit_2_split_goal_3
  | qcp_join_goals ].
Qed.

Lemma proof_of_positive_gcd_return_wit_1_split_goal_1 : positive_gcd_return_wit_1_split_goal_1.
Proof.
  unfold positive_gcd_return_wit_1_split_goal_1.
  intros rp lp l r Hr0 Hlpos Hlmax Hrnonneg Hrmax Hinv Hlppos Hlpmax Hrppos Hrpmax.
  subst r.
  rewrite Z.gcd_0_r in Hinv.
  rewrite Z.abs_eq in Hinv by lia.
  exact Hinv.
Qed.

Lemma proof_of_positive_gcd_return_wit_1 : positive_gcd_return_wit_1.
Proof.
  right.
  qcp_intros.
  qcp_split_all.
  all: first
  [ qcp_goal_apply proof_of_positive_gcd_return_wit_1_split_goal_1
  | qcp_join_goals ].
Qed.

Lemma proof_of_is_hankson_solution_safety_wit_2_split_goal_1 : is_hankson_solution_safety_wit_2_split_goal_1.
Proof.
  unfold is_hankson_solution_safety_wit_2_split_goal_1.
  intros a0 a1 b0 b1 x r1 r2 Hr2pos Hr2max Hr2gcd Hr1a Hr1pos Hr1max Hr1gcd Hpre Hxpos Hxle Hxdiv.
  apply dump_spatial_left.
  qcp_leaf.
Qed.

Lemma proof_of_is_hankson_solution_safety_wit_2_split_goal_2 : is_hankson_solution_safety_wit_2_split_goal_2.
Proof.
  unfold is_hankson_solution_safety_wit_2_split_goal_2.
  intros a0 a1 b0 b1 x r1 r2 Hr2pos Hr2max Hr2gcd Hr1a Hr1pos Hr1max Hr1gcd Hpre Hxpos Hxle Hxdiv.
  apply dump_spatial_left.
  qcp_leaf.
Qed.

Lemma proof_of_is_hankson_solution_safety_wit_2 : is_hankson_solution_safety_wit_2.
Proof.
  right.
  intros b1 b0 a1 a0 x r1 r2 Hr2pos Hr2max Hr2gcd Hr1a Hr1pos Hr1max Hr1gcd Hpre Hxpos Hxle Hxdiv.
  apply _derivable1_andp_intros.
  - exact (proof_of_is_hankson_solution_safety_wit_2_split_goal_1
      b1 b0 a1 a0 x r1 r2 Hr2pos Hr2max Hr2gcd Hr1a Hr1pos Hr1max Hr1gcd Hpre Hxpos Hxle Hxdiv).
  - exact (proof_of_is_hankson_solution_safety_wit_2_split_goal_2
      b1 b0 a1 a0 x r1 r2 Hr2pos Hr2max Hr2gcd Hr1a Hr1pos Hr1max Hr1gcd Hpre Hxpos Hxle Hxdiv).
Qed.

Lemma proof_of_is_hankson_solution_return_wit_1_split_goal_1 : is_hankson_solution_return_wit_1_split_goal_1.
Proof.
  unfold is_hankson_solution_return_wit_1_split_goal_1.
  intros a0 a1 b0 b1 x r1 r2 Hq Hr2pos Hr2max Hr2gcd Hr1a Hr1pos Hr1max Hr1gcd Hpre Hxpos Hxle Hxdiv.
  symmetry.
  eapply p1072_indicator_zero_quot_c with (g := r2).
  - exact Hpre.
  - exact Hxpos.
  - exact Hr2gcd.
  - exact Hq.
Qed.

Lemma proof_of_is_hankson_solution_return_wit_1 : is_hankson_solution_return_wit_1.
Proof.
  right.
  qcp_intros.
  qcp_split_all.
  all: first
  [ qcp_goal_apply proof_of_is_hankson_solution_return_wit_1_split_goal_1
  | qcp_join_goals ].
Qed.

Lemma proof_of_is_hankson_solution_return_wit_2_split_goal_1 : is_hankson_solution_return_wit_2_split_goal_1.
Proof.
  unfold is_hankson_solution_return_wit_2_split_goal_1.
  intros a0 a1 b0 b1 x r1 r2 Hq Hr2pos Hr2max Hr2gcd Hr1a Hr1pos Hr1max Hr1gcd Hpre Hxpos Hxle Hxdiv.
  symmetry.
  eapply p1072_indicator_one_tests_c with (g := r1) (h := r2).
  - exact Hpre.
  - exact Hxpos.
  - exact Hr1gcd.
  - exact Hr1a.
  - exact Hr2gcd.
  - exact Hq.
Qed.

Lemma proof_of_is_hankson_solution_return_wit_2 : is_hankson_solution_return_wit_2.
Proof.
  right.
  qcp_intros.
  qcp_split_all.
  all: first
  [ qcp_goal_apply proof_of_is_hankson_solution_return_wit_2_split_goal_1
  | qcp_join_goals ].
Qed.

Lemma proof_of_is_hankson_solution_return_wit_3_split_goal_1 : is_hankson_solution_return_wit_3_split_goal_1.
Proof.
  unfold is_hankson_solution_return_wit_3_split_goal_1.
  intros a0 a1 b0 b1 x r Hne Hrpos Hrmax Hrgcd Hpre Hxpos Hxle Hxdiv.
  symmetry.
  eapply p1072_indicator_zero_gcd with (g := r).
  - exact Hrgcd.
  - exact Hne.
Qed.

Lemma proof_of_is_hankson_solution_return_wit_3 : is_hankson_solution_return_wit_3.
Proof.
  right.
  qcp_intros.
  qcp_split_all.
  all: first
  [ qcp_goal_apply proof_of_is_hankson_solution_return_wit_3_split_goal_1
  | qcp_join_goals ].
Qed.

Lemma proof_of_is_hankson_solution_partial_solve_wit_1_pure_split_goal_1 : is_hankson_solution_partial_solve_wit_1_pure_split_goal_1.
Proof.
  unfold is_hankson_solution_partial_solve_wit_1_pure_split_goal_1.
  intros a0 a1 b0 b1 x H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 Hpre Hxpos Hxle Hxdiv.
  apply dump_spatial_left.
  qcp_leaf.
Qed.

Lemma proof_of_is_hankson_solution_partial_solve_wit_1_pure_split_goal_2 : is_hankson_solution_partial_solve_wit_1_pure_split_goal_2.
Proof.
  unfold is_hankson_solution_partial_solve_wit_1_pure_split_goal_2.
  intros a0 a1 b0 b1 x H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 Hpre Hxpos Hxle Hxdiv.
  apply dump_spatial_left.
  qcp_leaf.
Qed.

Lemma proof_of_is_hankson_solution_partial_solve_wit_1_pure_split_goal_3 : is_hankson_solution_partial_solve_wit_1_pure_split_goal_3.
Proof.
  unfold is_hankson_solution_partial_solve_wit_1_pure_split_goal_3.
  intros a0 a1 b0 b1 x H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 Hpre Hxpos Hxle Hxdiv.
  apply dump_spatial_left.
  qcp_leaf.
Qed.

Lemma proof_of_is_hankson_solution_partial_solve_wit_1_pure : is_hankson_solution_partial_solve_wit_1_pure.
Proof.
  right.
  qcp_intros.
  qcp_split_all.
  all: dump_pre_spatial; qcp_leaf.
Qed.

Lemma proof_of_is_hankson_solution_partial_solve_wit_2_pure_split_goal_1 : is_hankson_solution_partial_solve_wit_2_pure_split_goal_1.
Proof.
  unfold is_hankson_solution_partial_solve_wit_2_pure_split_goal_1.
  intros a0 a1 b0 b1 x r H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 Hreta Hretpos Hretmax Hretgcd Hpre Hxpos Hxle Hxdiv.
  apply dump_spatial_left.
  qcp_leaf.
Qed.

Lemma proof_of_is_hankson_solution_partial_solve_wit_2_pure_split_goal_2 : is_hankson_solution_partial_solve_wit_2_pure_split_goal_2.
Proof.
  unfold is_hankson_solution_partial_solve_wit_2_pure_split_goal_2.
  intros a0 a1 b0 b1 x r H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 Hreta Hretpos Hretmax Hretgcd Hpre Hxpos Hxle Hxdiv.
  apply dump_spatial_left.
  qcp_leaf.
Qed.

Lemma proof_of_is_hankson_solution_partial_solve_wit_2_pure_split_goal_3 : is_hankson_solution_partial_solve_wit_2_pure_split_goal_3.
Proof.
  unfold is_hankson_solution_partial_solve_wit_2_pure_split_goal_3.
  intros a0 a1 b0 b1 x r H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 Hreta Hretpos Hretmax Hretgcd Hpre Hxpos Hxle Hxdiv.
  apply dump_spatial_left.
  qcp_leaf.
Qed.

Lemma proof_of_is_hankson_solution_partial_solve_wit_2_pure : is_hankson_solution_partial_solve_wit_2_pure.
Proof.
  right.
  qcp_intros.
  qcp_split_all.
  all: dump_pre_spatial; qcp_leaf.
Qed.

Lemma proof_of_count_hankson_solutions_entail_wit_1_split_goal_1 : count_hankson_solutions_entail_wit_1_split_goal_1.
Proof.
  unfold count_hankson_solutions_entail_wit_1_split_goal_1.
  intros a0 a1 b0 b1 Hpre.
  symmetry. apply p1072_processed_zero. exact Hpre.
Qed.

Lemma proof_of_count_hankson_solutions_entail_wit_1_split_goal_2 : count_hankson_solutions_entail_wit_1_split_goal_2.
Proof.
  unfold count_hankson_solutions_entail_wit_1_split_goal_2.
  intros a0 a1 b0 b1 Hpre.
  pose proof (p1072_pre_b1_pos a0 a1 b0 b1 Hpre).
  lia.
Qed.

Lemma proof_of_count_hankson_solutions_entail_wit_1 : count_hankson_solutions_entail_wit_1.
Proof.
  right.
  qcp_intros.
  qcp_split_all.
  all: first
  [ qcp_goal_apply proof_of_count_hankson_solutions_entail_wit_1_split_goal_1
  | qcp_join_goals ].
Qed.

Lemma proof_of_count_hankson_solutions_entail_wit_2_1_split_goal_1 : count_hankson_solutions_entail_wit_2_1_split_goal_1.
Proof.
  unfold count_hankson_solutions_entail_wit_2_1_split_goal_1.
  intros a0 a1 b0 b1 d ans r r2 Hr2ind Hr2lo Hr2hi Hneq Hrind Hrlo Hrhi Hmod Hle Hpre Hdpos Hdmax Hold HAnsLo HAnsHi HAns Hpre2.
  pose proof (p1072_processed_pair_c a0 a1 b0 b1 d Hpre Hdpos Hneq Hmod Hle) as Hstep.
  lia.
Qed.

Lemma proof_of_count_hankson_solutions_entail_wit_2_1_split_goal_2 : count_hankson_solutions_entail_wit_2_1_split_goal_2.
Proof.
  unfold count_hankson_solutions_entail_wit_2_1_split_goal_2.
  intros a0 a1 b0 b1 d ans r r2 Hr2ind Hr2lo Hr2hi Hneq Hrind Hrlo Hrhi Hmod Hle Hpre Hdpos Hdmax Hold HAnsLo HAnsHi HAns Hpre2.
  pose proof (p1072_next_bound_c a0 a1 b0 b1 d Hpre Hdpos Hdmax Hle) as [_ Hsq].
  nia.
Qed.

Lemma proof_of_count_hankson_solutions_entail_wit_2_1_split_goal_3 : count_hankson_solutions_entail_wit_2_1_split_goal_3.
Proof.
  unfold count_hankson_solutions_entail_wit_2_1_split_goal_3.
  intros a0 a1 b0 b1 d ans r r2 Hr2ind Hr2lo Hr2hi Hneq Hrind Hrlo Hrhi Hmod Hle Hpre Hdpos Hdmax Hold HAnsLo HAnsHi HAns Hpre2.
  pose proof (p1072_next_bound_c a0 a1 b0 b1 d Hpre Hdpos Hdmax Hle) as [Hmax _].
  exact Hmax.
Qed.

Lemma proof_of_count_hankson_solutions_entail_wit_2_1 : count_hankson_solutions_entail_wit_2_1.
Proof.
  right.
  qcp_intros.
  qcp_split_all.
  all: first
  [ qcp_goal_apply proof_of_count_hankson_solutions_entail_wit_2_1_split_goal_1
  | qcp_goal_apply proof_of_count_hankson_solutions_entail_wit_2_1_split_goal_2
  | qcp_goal_apply proof_of_count_hankson_solutions_entail_wit_2_1_split_goal_3
  | qcp_join_goals ].
Qed.

Lemma proof_of_count_hankson_solutions_entail_wit_2_2_split_goal_1 : count_hankson_solutions_entail_wit_2_2_split_goal_1.
Proof.
  unfold count_hankson_solutions_entail_wit_2_2_split_goal_1.
  intros a0 a1 b0 b1 d ans r Hsq Hrind Hrlo Hrhi Hmod Hle Hpre Hdpos Hdmax Hold HAnsLo HAnsHi HAns Hpre2.
  pose proof (p1072_processed_square_c a0 a1 b0 b1 d Hpre Hdpos Hmod Hsq) as Hstep.
  lia.
Qed.

Lemma proof_of_count_hankson_solutions_entail_wit_2_2_split_goal_2 : count_hankson_solutions_entail_wit_2_2_split_goal_2.
Proof.
  unfold count_hankson_solutions_entail_wit_2_2_split_goal_2.
  intros a0 a1 b0 b1 d ans r Hsq Hrind Hrlo Hrhi Hmod Hle Hpre Hdpos Hdmax Hold HAnsLo HAnsHi HAns Hpre2.
  pose proof (p1072_next_bound_c a0 a1 b0 b1 d Hpre Hdpos Hdmax Hle) as [_ Hsq2].
  nia.
Qed.

Lemma proof_of_count_hankson_solutions_entail_wit_2_2_split_goal_3 : count_hankson_solutions_entail_wit_2_2_split_goal_3.
Proof.
  unfold count_hankson_solutions_entail_wit_2_2_split_goal_3.
  intros a0 a1 b0 b1 d ans r Hsq Hrind Hrlo Hrhi Hmod Hle Hpre Hdpos Hdmax Hold HAnsLo HAnsHi HAns Hpre2.
  pose proof (p1072_next_bound_c a0 a1 b0 b1 d Hpre Hdpos Hdmax Hle) as [Hmax _].
  exact Hmax.
Qed.

Lemma proof_of_count_hankson_solutions_entail_wit_2_2 : count_hankson_solutions_entail_wit_2_2.
Proof.
  right.
  qcp_intros.
  qcp_split_all.
  all: first
  [ qcp_goal_apply proof_of_count_hankson_solutions_entail_wit_2_2_split_goal_1
  | qcp_goal_apply proof_of_count_hankson_solutions_entail_wit_2_2_split_goal_2
  | qcp_goal_apply proof_of_count_hankson_solutions_entail_wit_2_2_split_goal_3
  | qcp_join_goals ].
Qed.

Lemma proof_of_count_hankson_solutions_entail_wit_2_3_split_goal_1 : count_hankson_solutions_entail_wit_2_3_split_goal_1.
Proof.
  unfold count_hankson_solutions_entail_wit_2_3_split_goal_1.
  intros a0 a1 b0 b1 d ans Hnd Hle Hpre Hdpos Hdmax Hold HAnsLo HAnsHi HAns Hpre2.
  pose proof (p1072_processed_nondivisor_c a0 a1 b0 b1 d Hpre Hdpos Hnd) as Hstep.
  lia.
Qed.

Lemma proof_of_count_hankson_solutions_entail_wit_2_3_split_goal_2 : count_hankson_solutions_entail_wit_2_3_split_goal_2.
Proof.
  unfold count_hankson_solutions_entail_wit_2_3_split_goal_2.
  intros a0 a1 b0 b1 d ans Hnd Hle Hpre Hdpos Hdmax Hold HAnsLo HAnsHi HAns Hpre2.
  pose proof (p1072_next_bound_c a0 a1 b0 b1 d Hpre Hdpos Hdmax Hle) as [_ Hsq].
  nia.
Qed.

Lemma proof_of_count_hankson_solutions_entail_wit_2_3_split_goal_3 : count_hankson_solutions_entail_wit_2_3_split_goal_3.
Proof.
  unfold count_hankson_solutions_entail_wit_2_3_split_goal_3.
  intros a0 a1 b0 b1 d ans Hnd Hle Hpre Hdpos Hdmax Hold HAnsLo HAnsHi HAns Hpre2.
  pose proof (p1072_next_bound_c a0 a1 b0 b1 d Hpre Hdpos Hdmax Hle) as [Hmax _].
  exact Hmax.
Qed.

Lemma proof_of_count_hankson_solutions_entail_wit_2_3 : count_hankson_solutions_entail_wit_2_3.
Proof.
  right.
  qcp_intros.
  qcp_split_all.
  all: first
  [ qcp_goal_apply proof_of_count_hankson_solutions_entail_wit_2_3_split_goal_1
  | qcp_goal_apply proof_of_count_hankson_solutions_entail_wit_2_3_split_goal_2
  | qcp_goal_apply proof_of_count_hankson_solutions_entail_wit_2_3_split_goal_3
  | qcp_join_goals ].
Qed.

Lemma proof_of_count_hankson_solutions_return_wit_1_split_goal_1 : count_hankson_solutions_return_wit_1_split_goal_1.
Proof.
  unfold count_hankson_solutions_return_wit_1_split_goal_1.
  intros a0 a1 b0 b1 d ans Hexit Hpre Hdpos Hdmax Hold HAnsLo HAnsHi HAns Hpre2.
  pose proof (p1072_processed_complete_c a0 a1 b0 b1 d Hpre Hdpos Hexit) as Hpc.
  pose proof (p1072_count_le_b1 a0 a1 b0 b1 Hpre) as Hcb.
  lia.
Qed.

Lemma proof_of_count_hankson_solutions_return_wit_1_split_goal_2 : count_hankson_solutions_return_wit_1_split_goal_2.
Proof.
  unfold count_hankson_solutions_return_wit_1_split_goal_2.
  intros a0 a1 b0 b1 d ans Hexit Hpre Hdpos Hdmax Hold HAnsLo HAnsHi HAns Hpre2.
  pose proof (p1072_processed_complete_c a0 a1 b0 b1 d Hpre Hdpos Hexit) as Hpc.
  unfold p1072_spec. lia.
Qed.

Lemma proof_of_count_hankson_solutions_return_wit_1 : count_hankson_solutions_return_wit_1.
Proof.
  right.
  qcp_intros.
  qcp_split_all.
  all: first
  [ qcp_goal_apply proof_of_count_hankson_solutions_return_wit_1_split_goal_1
  | qcp_goal_apply proof_of_count_hankson_solutions_return_wit_1_split_goal_2
  | qcp_join_goals ].
Qed.

Lemma proof_of_count_hankson_solutions_partial_solve_wit_1_pure_split_goal_1 : count_hankson_solutions_partial_solve_wit_1_pure_split_goal_1.
Proof.
  intros a0 a1 b0 b1 ans d H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24; apply dump_spatial_left.
  apply p1072_divisor_le_b1_c; qcp_leaf.
Qed.

Lemma proof_of_count_hankson_solutions_partial_solve_wit_1_pure : count_hankson_solutions_partial_solve_wit_1_pure.
Proof.
  right.
  intros b1 b0 a1 a0 d ans H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24.
  exact (proof_of_count_hankson_solutions_partial_solve_wit_1_pure_split_goal_1 b1 b0 a1 a0 d ans H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24).
Qed.

Lemma proof_of_count_hankson_solutions_partial_solve_wit_2_pure_split_goal_1 : count_hankson_solutions_partial_solve_wit_2_pure_split_goal_1.
Proof.
  intros a0 a1 b0 b1 ans d r H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30; apply dump_spatial_left.
  apply p1072_partner_le_b1_c; qcp_leaf.
Qed.

Lemma proof_of_count_hankson_solutions_partial_solve_wit_2_pure_split_goal_2 : count_hankson_solutions_partial_solve_wit_2_pure_split_goal_2.
Proof.
  intros a0 a1 b0 b1 ans d r H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30; apply dump_spatial_left.
  apply p1072_partner_mod_zero_c; qcp_leaf.
Qed.

Lemma proof_of_count_hankson_solutions_partial_solve_wit_2_pure : count_hankson_solutions_partial_solve_wit_2_pure.
Proof.
  right.
  intros b1 b0 a1 a0 d ans r H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30.
  apply _derivable1_andp_intros.
  - exact (proof_of_count_hankson_solutions_partial_solve_wit_2_pure_split_goal_1 b1 b0 a1 a0 d ans r H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30).
  - exact (proof_of_count_hankson_solutions_partial_solve_wit_2_pure_split_goal_2 b1 b0 a1 a0 d ans r H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30).
Qed.

Module CheckedAutomaticObligations.

Lemma proof_of_positive_gcd_safety_wit_1 : positive_gcd_safety_wit_1.
Proof. qcp_simple_entail. Qed.

Lemma proof_of_positive_gcd_safety_wit_2 : positive_gcd_safety_wit_2.
Proof. qcp_simple_entail. Qed.

Lemma proof_of_positive_gcd_entail_wit_1 : positive_gcd_entail_wit_1.
Proof. qcp_simple_entail. Qed.

Lemma proof_of_is_hankson_solution_safety_wit_1 : is_hankson_solution_safety_wit_1.
Proof. qcp_simple_entail. Qed.

Lemma proof_of_is_hankson_solution_safety_wit_3 : is_hankson_solution_safety_wit_3.
Proof. qcp_simple_entail. Qed.

Lemma proof_of_is_hankson_solution_safety_wit_4 : is_hankson_solution_safety_wit_4.
Proof. qcp_simple_entail. Qed.

Lemma proof_of_is_hankson_solution_safety_wit_5 : is_hankson_solution_safety_wit_5.
Proof. qcp_simple_entail. Qed.

Lemma proof_of_is_hankson_solution_partial_solve_wit_1 : is_hankson_solution_partial_solve_wit_1.
Proof. intro; qcp_simple_entail. Qed.

Lemma proof_of_is_hankson_solution_partial_solve_wit_2 : is_hankson_solution_partial_solve_wit_2.
Proof. intro; qcp_simple_entail. Qed.

Lemma proof_of_count_hankson_solutions_safety_wit_1 : count_hankson_solutions_safety_wit_1.
Proof. qcp_simple_entail. Qed.

Lemma proof_of_count_hankson_solutions_safety_wit_2 : count_hankson_solutions_safety_wit_2.
Proof. qcp_simple_entail. Qed.

Lemma proof_of_count_hankson_solutions_safety_wit_3 : count_hankson_solutions_safety_wit_3.
Proof. qcp_simple_entail. Qed.

Lemma proof_of_count_hankson_solutions_safety_wit_4 : count_hankson_solutions_safety_wit_4.
Proof. qcp_simple_entail. Qed.

Lemma proof_of_count_hankson_solutions_safety_wit_5 : count_hankson_solutions_safety_wit_5.
Proof. qcp_simple_entail. Qed.

Lemma proof_of_count_hankson_solutions_safety_wit_6 : count_hankson_solutions_safety_wit_6.
Proof. qcp_simple_entail. Qed.

Lemma proof_of_count_hankson_solutions_safety_wit_7 : count_hankson_solutions_safety_wit_7.
Proof. qcp_simple_entail. Qed.

Lemma proof_of_count_hankson_solutions_safety_wit_8 : count_hankson_solutions_safety_wit_8.
Proof. qcp_simple_entail. Qed.

Lemma proof_of_count_hankson_solutions_safety_wit_9 : count_hankson_solutions_safety_wit_9.
Proof. qcp_simple_entail. Qed.

Lemma proof_of_count_hankson_solutions_safety_wit_10 : count_hankson_solutions_safety_wit_10.
Proof. qcp_simple_entail. Qed.

Lemma proof_of_count_hankson_solutions_safety_wit_11 : count_hankson_solutions_safety_wit_11.
Proof. qcp_simple_entail. Qed.

Lemma proof_of_count_hankson_solutions_safety_wit_12 : count_hankson_solutions_safety_wit_12.
Proof. qcp_simple_entail. Qed.

Lemma proof_of_count_hankson_solutions_safety_wit_13 : count_hankson_solutions_safety_wit_13.
Proof. qcp_simple_entail. Qed.

Lemma proof_of_count_hankson_solutions_safety_wit_14 : count_hankson_solutions_safety_wit_14.
Proof. qcp_simple_entail. Qed.

Lemma proof_of_count_hankson_solutions_partial_solve_wit_1 : count_hankson_solutions_partial_solve_wit_1.
Proof.
  intros _.
  aggressive_pre_process.
  qcp_split_all.
  all: first
  [ solve [apply p1072_divisor_le_b1_c; qcp_leaf]
  | qcp_join_goals ].
Qed.

Lemma proof_of_count_hankson_solutions_partial_solve_wit_2 : count_hankson_solutions_partial_solve_wit_2.
Proof.
  intros _.
  aggressive_pre_process.
  qcp_split_all.
  all: first
  [ solve [apply p1072_partner_mod_zero_c; qcp_leaf]
  | solve [apply p1072_partner_le_b1_c; qcp_leaf]
  | qcp_join_goals ].
Qed.

End CheckedAutomaticObligations.
