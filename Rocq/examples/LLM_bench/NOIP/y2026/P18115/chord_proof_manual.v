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
From SimpleC.EE.LLM_bench.NOIP.y2026.P18115 Require Import chord_goal.
From SimpleC.EE.LLM_bench.NOIP.y2026.P18115 Require Import chord_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2026.P18115.chord_lib.
Local Open Scope sac.

Lemma proof_of_abs_return_wit_1_split_goal_1 : abs_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto). all:
  change (x = Z.abs x);
  rewrite Z.abs_eq by lia;
  reflexivity.
Qed.

Lemma proof_of_abs_return_wit_1 : abs_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_abs_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_abs_return_wit_2_split_goal_1 : abs_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto). all:
  change (-x = Z.abs x);
  rewrite Z.abs_neq by lia;
  reflexivity.
Qed.

Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_abs_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_gcd_return_wit_1_split_goal_1 : gcd_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto). all:
  rewrite PreH1;
  change (Z.gcd y (Z.rem x y) = Z.gcd x y);
  rewrite (Z.gcd_comm y (Z.rem x y));
  rewrite Z.gcd_rem by assumption;
  apply Z.gcd_comm.
Qed.

Lemma proof_of_gcd_return_wit_1 : gcd_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_gcd_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_gcd_return_wit_2_split_goal_1 : gcd_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto). all:
  change (retval = Z.gcd x 0);
  rewrite Z.gcd_0_r;
  exact PreH1.
Qed.

Lemma proof_of_gcd_return_wit_2 : gcd_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_gcd_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_gcd_partial_solve_wit_2_pure_split_goal_1 : gcd_partial_solve_wit_2_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto). all:
  dump_pre_spatial;
  change (0 <= Z.rem x y);
  rewrite Z.rem_mod_nonneg by lia;
  pose proof (Z.mod_pos_bound x y ltac:(lia));
  lia.
Qed.

Lemma proof_of_gcd_partial_solve_wit_2_pure_split_goal_2 : gcd_partial_solve_wit_2_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto). all:
  dump_pre_spatial;
  change (Z.rem x y <= 1999999998);
  rewrite Z.rem_mod_nonneg by lia;
  pose proof (Z.mod_pos_bound x y ltac:(lia));
  lia.
Qed.

Lemma proof_of_gcd_partial_solve_wit_2_pure : gcd_partial_solve_wit_2_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_gcd_partial_solve_wit_2_pure_split_goal_1.
  - Goal_apply proof_of_gcd_partial_solve_wit_2_pure_split_goal_2.
Qed.

Lemma proof_of_candidate_lcm_safety_wit_2_split_goal_1 : candidate_lcm_safety_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  change ((divisor - Z.rem a divisor) <= 2147483647).
  pose proof (Z.rem_bound_pos a divisor ltac:(lia) ltac:(lia)) as Ha.
  lia.
Qed.

Lemma proof_of_candidate_lcm_safety_wit_2_split_goal_2 : candidate_lcm_safety_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  change (-2147483648 <= (divisor - Z.rem a divisor)).
  pose proof (Z.rem_bound_pos a divisor ltac:(lia) ltac:(lia)) as Ha.
  lia.
Qed.

Lemma proof_of_candidate_lcm_safety_wit_2 : candidate_lcm_safety_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_candidate_lcm_safety_wit_2_split_goal_1.
  - Goal_apply proof_of_candidate_lcm_safety_wit_2_split_goal_2.
Qed.

Lemma proof_of_candidate_lcm_safety_wit_4_split_goal_1 : candidate_lcm_safety_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  change ((a + Z.rem (divisor - Z.rem a divisor) divisor) <= 2147483647).
  pose proof (Z.rem_bound_pos a divisor ltac:(lia) ltac:(lia)) as Ha.
  pose proof (Z.rem_bound_pos (divisor - Z.rem a divisor) divisor ltac:(lia) ltac:(lia)) as He.
  lia.
Qed.

Lemma proof_of_candidate_lcm_safety_wit_4_split_goal_2 : candidate_lcm_safety_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  change (-2147483648 <= (a + Z.rem (divisor - Z.rem a divisor) divisor)).
  pose proof (Z.rem_bound_pos a divisor ltac:(lia) ltac:(lia)) as Ha.
  pose proof (Z.rem_bound_pos (divisor - Z.rem a divisor) divisor ltac:(lia) ltac:(lia)) as He.
  lia.
Qed.

Lemma proof_of_candidate_lcm_safety_wit_4 : candidate_lcm_safety_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_candidate_lcm_safety_wit_4_split_goal_1.
  - Goal_apply proof_of_candidate_lcm_safety_wit_4_split_goal_2.
Qed.

Lemma proof_of_candidate_lcm_safety_wit_5_split_goal_1 : candidate_lcm_safety_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  change ((b + Z.rem (divisor - Z.rem a divisor) divisor) <= 2147483647).
  pose proof (Z.rem_bound_pos a divisor ltac:(lia) ltac:(lia)) as Ha.
  pose proof (Z.rem_bound_pos (divisor - Z.rem a divisor) divisor ltac:(lia) ltac:(lia)) as He.
  lia.
Qed.

Lemma proof_of_candidate_lcm_safety_wit_5_split_goal_2 : candidate_lcm_safety_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  change (-2147483648 <= (b + Z.rem (divisor - Z.rem a divisor) divisor)).
  pose proof (Z.rem_bound_pos a divisor ltac:(lia) ltac:(lia)) as Ha.
  pose proof (Z.rem_bound_pos (divisor - Z.rem a divisor) divisor ltac:(lia) ltac:(lia)) as He.
  lia.
Qed.

Lemma proof_of_candidate_lcm_safety_wit_5 : candidate_lcm_safety_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_candidate_lcm_safety_wit_5_split_goal_1.
  - Goal_apply proof_of_candidate_lcm_safety_wit_5_split_goal_2.
Qed.

Lemma proof_of_candidate_lcm_safety_wit_6_split_goal_1 : candidate_lcm_safety_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst retval.
  pose proof (chord_candidate_properties__candidate_lcm_result a b divisor ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hprops.
  cbn zeta in Hprops. lia.
Qed.

Lemma proof_of_candidate_lcm_safety_wit_6_split_goal_2 : candidate_lcm_safety_wit_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst retval.
  pose proof (chord_candidate_properties__candidate_lcm_result a b divisor ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hprops.
  cbn zeta in Hprops. lia.
Qed.

Lemma proof_of_candidate_lcm_safety_wit_6 : candidate_lcm_safety_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_candidate_lcm_safety_wit_6_split_goal_1.
  - Goal_apply proof_of_candidate_lcm_safety_wit_6_split_goal_2.
Qed.

Lemma proof_of_candidate_lcm_safety_wit_7_split_goal_1 : candidate_lcm_safety_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  left.
  pose proof (chord_alignment_bounds__candidate_lcm_result a divisor ltac:(lia) ltac:(lia)) as [Hr He].
  lia.
Qed.

Lemma proof_of_candidate_lcm_safety_wit_7_split_goal_2 : candidate_lcm_safety_wit_7_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst retval.
  pose proof (chord_candidate_properties__candidate_lcm_result a b divisor ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hprops.
  cbn zeta in Hprops. lia.
Qed.

Lemma proof_of_candidate_lcm_safety_wit_7 : candidate_lcm_safety_wit_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_candidate_lcm_safety_wit_7_split_goal_1.
  - Goal_apply proof_of_candidate_lcm_safety_wit_7_split_goal_2.
Qed.

Lemma proof_of_candidate_lcm_return_wit_1_split_goal_1 : candidate_lcm_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst retval.
  pose proof (chord_candidate_properties__candidate_lcm_result a b divisor ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hprops.
  cbn zeta in Hprops. tauto.
Qed.

Lemma proof_of_candidate_lcm_return_wit_1_split_goal_2 : candidate_lcm_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst retval.
  pose proof (chord_candidate_properties__candidate_lcm_result a b divisor ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hprops.
  cbn zeta in Hprops. tauto.
Qed.

Lemma proof_of_candidate_lcm_return_wit_1_split_goal_3 : candidate_lcm_return_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst retval.
  pose proof (chord_candidate_properties__candidate_lcm_result a b divisor ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hprops.
  cbn zeta in Hprops. tauto.
Qed.

Lemma proof_of_candidate_lcm_return_wit_1 : candidate_lcm_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_candidate_lcm_return_wit_1_split_goal_1.
  - Goal_apply proof_of_candidate_lcm_return_wit_1_split_goal_2.
  - Goal_apply proof_of_candidate_lcm_return_wit_1_split_goal_3.
Qed.

Lemma proof_of_candidate_lcm_partial_solve_wit_1_pure_split_goal_1 : candidate_lcm_partial_solve_wit_1_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  change (0 <= (a + Z.rem (divisor - Z.rem a divisor) divisor)).
  pose proof (Z.rem_bound_pos a divisor ltac:(lia) ltac:(lia)) as Ha.
  pose proof (Z.rem_bound_pos (divisor - Z.rem a divisor) divisor ltac:(lia) ltac:(lia)) as He.
  lia.
Qed.

Lemma proof_of_candidate_lcm_partial_solve_wit_1_pure_split_goal_2 : candidate_lcm_partial_solve_wit_1_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  change ((a + Z.rem (divisor - Z.rem a divisor) divisor) <= 1999999998).
  pose proof (Z.rem_bound_pos a divisor ltac:(lia) ltac:(lia)) as Ha.
  pose proof (Z.rem_bound_pos (divisor - Z.rem a divisor) divisor ltac:(lia) ltac:(lia)) as He.
  lia.
Qed.

Lemma proof_of_candidate_lcm_partial_solve_wit_1_pure_split_goal_3 : candidate_lcm_partial_solve_wit_1_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  change (0 <= (b + Z.rem (divisor - Z.rem a divisor) divisor)).
  pose proof (Z.rem_bound_pos a divisor ltac:(lia) ltac:(lia)) as Ha.
  pose proof (Z.rem_bound_pos (divisor - Z.rem a divisor) divisor ltac:(lia) ltac:(lia)) as He.
  lia.
Qed.

Lemma proof_of_candidate_lcm_partial_solve_wit_1_pure_split_goal_4 : candidate_lcm_partial_solve_wit_1_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  change ((b + Z.rem (divisor - Z.rem a divisor) divisor) <= 1999999998).
  pose proof (Z.rem_bound_pos a divisor ltac:(lia) ltac:(lia)) as Ha.
  pose proof (Z.rem_bound_pos (divisor - Z.rem a divisor) divisor ltac:(lia) ltac:(lia)) as He.
  lia.
Qed.

Lemma proof_of_candidate_lcm_partial_solve_wit_1_pure : candidate_lcm_partial_solve_wit_1_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_candidate_lcm_partial_solve_wit_1_pure_split_goal_1.
  - Goal_apply proof_of_candidate_lcm_partial_solve_wit_1_pure_split_goal_2.
  - Goal_apply proof_of_candidate_lcm_partial_solve_wit_1_pure_split_goal_3.
  - Goal_apply proof_of_candidate_lcm_partial_solve_wit_1_pure_split_goal_4.
Qed.

Lemma proof_of_shortest_chord_safety_wit_2_split_goal_1 : shortest_chord_safety_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial. subst.
  pose proof (chord_initial_lcm_formula__shortest_initial_and_call_bounds a b ltac:(lia) ltac:(lia)) as [Hg [Hq Hl]].
  pose proof (chord_quot_bounds__shortest_initial_and_call_bounds a (Z.gcd a b) ltac:(lia) ltac:(lia)).
  nia.
Qed.

Lemma proof_of_shortest_chord_safety_wit_2_split_goal_2 : shortest_chord_safety_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial. subst.
  pose proof (chord_initial_lcm_formula__shortest_initial_and_call_bounds a b ltac:(lia) ltac:(lia)) as [Hg [Hq Hl]].
  nia.
Qed.

Lemma proof_of_shortest_chord_safety_wit_2 : shortest_chord_safety_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_shortest_chord_safety_wit_2_split_goal_1.
  - Goal_apply proof_of_shortest_chord_safety_wit_2_split_goal_2.
Qed.

Lemma proof_of_shortest_chord_safety_wit_3_split_goal_1 : shortest_chord_safety_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_shortest_chord_safety_wit_3_split_goal_2 : shortest_chord_safety_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial. subst.
  pose proof (chord_initial_lcm_formula__shortest_initial_and_call_bounds a b ltac:(lia) ltac:(lia)) as [Hg [Hq Hl]]. lia.
Qed.

Lemma proof_of_shortest_chord_safety_wit_3 : shortest_chord_safety_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_shortest_chord_safety_wit_3_split_goal_1.
  - Goal_apply proof_of_shortest_chord_safety_wit_3_split_goal_2.
Qed.

Lemma proof_of_shortest_chord_entail_wit_1_split_goal_1 : shortest_chord_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst. apply chord_initial_coverage__shortest_initial_and_call_bounds; lia.
Qed.

Lemma proof_of_shortest_chord_entail_wit_1_split_goal_2 : shortest_chord_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst.
  pose proof (chord_initial_lcm_formula__shortest_initial_and_call_bounds a b ltac:(lia) ltac:(lia)) as [Hg [Hq Hl]].
  pose proof (chord_quot_bounds__shortest_initial_and_call_bounds a (Z.gcd a b) ltac:(lia) ltac:(lia)). nia.
Qed.

Lemma proof_of_shortest_chord_entail_wit_1_split_goal_3 : shortest_chord_entail_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst.
  pose proof (chord_initial_lcm_formula__shortest_initial_and_call_bounds a b ltac:(lia) ltac:(lia)) as [Hg [Hq Hl]]. nia.
Qed.

Lemma proof_of_shortest_chord_entail_wit_1_split_goal_4 : shortest_chord_entail_wit_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (subst; destruct (Z_le_gt_dec 0 (a-b));
    [rewrite Z.abs_eq by lia|rewrite Z.abs_neq by lia]; lia).
Qed.

Lemma proof_of_shortest_chord_entail_wit_1_split_goal_5 : shortest_chord_entail_wit_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (subst; destruct (Z_le_gt_dec 0 (a-b));
    [rewrite Z.abs_eq by lia|rewrite Z.abs_neq by lia]; lia).
Qed.

Lemma proof_of_shortest_chord_entail_wit_1 : shortest_chord_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_shortest_chord_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_shortest_chord_entail_wit_1_split_goal_2.
  - Goal_apply proof_of_shortest_chord_entail_wit_1_split_goal_3.
  - Goal_apply proof_of_shortest_chord_entail_wit_1_split_goal_4.
  - Goal_apply proof_of_shortest_chord_entail_wit_1_split_goal_5.
Qed.

Lemma proof_of_shortest_chord_entail_wit_2_1_split_goal_1 : shortest_chord_entail_wit_2_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst difference.
  rewrite Z.quot_div_nonneg in * by lia.
  assert (Hdiv : (divisor | Z.abs (a-b))).
  { apply Z.mod_divide; [lia |].
    rewrite <- Z.rem_mod_nonneg by lia. assumption. }
  eapply chord_coverage_pair_step__coverage_transitions with (old := answer);
    try lia; try exact Hdiv; try assumption.
  - rewrite PreH2. apply chord_alignment_attainable__coverage_transitions.
    destruct (chord_divisor_quotient_pair__coverage_transitions
      (Z.abs (a-b)) divisor ltac:(lia) ltac:(lia) Hdiv) as [Hpos _].
    exact Hpos.
Qed.

Lemma proof_of_shortest_chord_entail_wit_2_1 : shortest_chord_entail_wit_2_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_shortest_chord_entail_wit_2_1_split_goal_1.
Qed.

Lemma proof_of_shortest_chord_entail_wit_2_2_split_goal_1 : shortest_chord_entail_wit_2_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst difference.
  rewrite Z.quot_div_nonneg in * by lia.
  assert (Hdiv : (divisor | Z.abs (a-b))).
  { apply Z.mod_divide; [lia |].
    rewrite <- Z.rem_mod_nonneg by lia. assumption. }
  eapply chord_coverage_pair_step__coverage_transitions with (old := answer);
    try lia; try exact Hdiv; try assumption.
  - rewrite PreH2. apply chord_alignment_attainable__coverage_transitions.
    destruct (chord_divisor_quotient_pair__coverage_transitions
      (Z.abs (a-b)) divisor ltac:(lia) ltac:(lia) Hdiv) as [Hpos _].
    exact Hpos.
Qed.

Lemma proof_of_shortest_chord_entail_wit_2_2 : shortest_chord_entail_wit_2_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_shortest_chord_entail_wit_2_2_split_goal_1.
Qed.

Lemma proof_of_shortest_chord_entail_wit_2_3_split_goal_1 : shortest_chord_entail_wit_2_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst difference.
  rewrite Z.quot_div_nonneg in * by lia.
  assert (Hdiv : (divisor | Z.abs (a-b))).
  { apply Z.mod_divide; [lia |].
    rewrite <- Z.rem_mod_nonneg by lia. assumption. }
  eapply chord_coverage_pair_step__coverage_transitions with (old := answer);
    try lia; try exact Hdiv; try assumption.
  - rewrite PreH6. apply chord_alignment_attainable__coverage_transitions. lia.
Qed.

Lemma proof_of_shortest_chord_entail_wit_2_3 : shortest_chord_entail_wit_2_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_shortest_chord_entail_wit_2_3_split_goal_1.
Qed.

Lemma proof_of_shortest_chord_entail_wit_2_4_split_goal_1 : shortest_chord_entail_wit_2_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst difference.
  rewrite Z.quot_div_nonneg in * by lia.
  assert (Hdiv : (divisor | Z.abs (a-b))).
  { apply Z.mod_divide; [lia |].
    rewrite <- Z.rem_mod_nonneg by lia. assumption. }
  eapply chord_coverage_pair_step__coverage_transitions with (old := answer);
    try lia; try exact Hdiv; try assumption.
  - exact (proj1 PreH23).
Qed.

Lemma proof_of_shortest_chord_entail_wit_2_4 : shortest_chord_entail_wit_2_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_shortest_chord_entail_wit_2_4_split_goal_1.
Qed.

Lemma proof_of_shortest_chord_entail_wit_2_5_split_goal_1 : shortest_chord_entail_wit_2_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst difference.
  apply chord_coverage_skip_step__coverage_transitions; try lia; assumption.
Qed.

Lemma proof_of_shortest_chord_entail_wit_2_5 : shortest_chord_entail_wit_2_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_shortest_chord_entail_wit_2_5_split_goal_1.
Qed.

Lemma proof_of_shortest_chord_return_wit_1_split_goal_1 : shortest_chord_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia).
  eapply chord_coverage_minimum__global_minimum; eauto; lia.
Qed.

Lemma proof_of_shortest_chord_return_wit_1 : shortest_chord_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_shortest_chord_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_shortest_chord_return_wit_2_split_goal_1 : shortest_chord_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia).
  apply chord_equal_minimum__global_minimum. lia.
Qed.

Lemma proof_of_shortest_chord_return_wit_2 : shortest_chord_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_shortest_chord_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_shortest_chord_partial_solve_wit_4_pure_split_goal_1 : shortest_chord_partial_solve_wit_4_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (chord_square_quot_bounds__shortest_initial_and_call_bounds difference divisor ltac:(lia) ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma proof_of_shortest_chord_partial_solve_wit_4_pure_split_goal_2 : shortest_chord_partial_solve_wit_4_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (chord_square_quot_bounds__shortest_initial_and_call_bounds difference divisor ltac:(lia) ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma proof_of_shortest_chord_partial_solve_wit_4_pure : shortest_chord_partial_solve_wit_4_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_shortest_chord_partial_solve_wit_4_pure_split_goal_1.
  - Goal_apply proof_of_shortest_chord_partial_solve_wit_4_pure_split_goal_2.
Qed.

Lemma proof_of_shortest_chord_partial_solve_wit_5_pure_split_goal_1 : shortest_chord_partial_solve_wit_5_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (chord_square_quot_bounds__shortest_initial_and_call_bounds difference divisor ltac:(lia) ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma proof_of_shortest_chord_partial_solve_wit_5_pure_split_goal_2 : shortest_chord_partial_solve_wit_5_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (chord_square_quot_bounds__shortest_initial_and_call_bounds difference divisor ltac:(lia) ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma proof_of_shortest_chord_partial_solve_wit_5_pure : shortest_chord_partial_solve_wit_5_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_shortest_chord_partial_solve_wit_5_pure_split_goal_1.
  - Goal_apply proof_of_shortest_chord_partial_solve_wit_5_pure_split_goal_2.
Qed.
