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
From SimpleC.EE.LLM_bench.NOIP.y2008.P1149 Require Import matches_goal.
From SimpleC.EE.LLM_bench.NOIP.y2008.P1149 Require Import matches_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2008.P1149.matches_lib.
Local Open Scope sac.

Lemma proof_of_match_digit_return_wit_1_split_goal_1 : match_digit_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (digit = 0 \/ digit = 6 \/ digit = 9) as Hd by lia.
  destruct Hd as [Hd | [Hd | Hd]]; subst digit; reflexivity.
Qed.

Lemma proof_of_match_digit_return_wit_1 : match_digit_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_match_digit_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_match_digit_return_wit_2_split_goal_1 : match_digit_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(reflexivity).
Qed.

Lemma proof_of_match_digit_return_wit_2 : match_digit_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_match_digit_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_match_digit_return_wit_3_split_goal_1 : match_digit_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(reflexivity).
Qed.

Lemma proof_of_match_digit_return_wit_3 : match_digit_return_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_match_digit_return_wit_3_split_goal_1.
Qed.

Lemma proof_of_match_digit_return_wit_4_split_goal_1 : match_digit_return_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(reflexivity).
Qed.

Lemma proof_of_match_digit_return_wit_4 : match_digit_return_wit_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_match_digit_return_wit_4_split_goal_1.
Qed.

Lemma proof_of_match_digit_return_wit_5_split_goal_1 : match_digit_return_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(reflexivity).
Qed.

Lemma proof_of_match_digit_return_wit_5 : match_digit_return_wit_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_match_digit_return_wit_5_split_goal_1.
Qed.

Lemma proof_of_match_digit_return_wit_6_split_goal_1 : match_digit_return_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(reflexivity).
Qed.

Lemma proof_of_match_digit_return_wit_6 : match_digit_return_wit_6.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_match_digit_return_wit_6_split_goal_1.
Qed.

Lemma proof_of_match_digit_return_wit_7_split_goal_1 : match_digit_return_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(reflexivity).
Qed.

Lemma proof_of_match_digit_return_wit_7 : match_digit_return_wit_7.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_match_digit_return_wit_7_split_goal_1.
Qed.

Lemma proof_of_match_digit_return_wit_8_split_goal_1 : match_digit_return_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(reflexivity).
Qed.

Lemma proof_of_match_digit_return_wit_8 : match_digit_return_wit_8.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_match_digit_return_wit_8_split_goal_1.
Qed.

Lemma proof_of_match_equations_safety_wit_4_split_goal_1 : match_equations_safety_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH11 ltac:(lia)) as [[Hquot Hrem0] Hrem9].
  specialize (PreH12 (i ÷ 10) Hquot).
  destruct PreH12 as [[Hdec Hlower] Hupper].
  dump_pre_spatial.
  rewrite Z.sub_0_r.
  lia.
Qed.

Lemma proof_of_match_equations_safety_wit_4_split_goal_2 : match_equations_safety_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH11 ltac:(lia)) as [[Hquot Hrem0] Hrem9].
  specialize (PreH12 (i ÷ 10) Hquot).
  destruct PreH12 as [[Hdec Hlower] Hupper].
  dump_pre_spatial.
  rewrite Z.sub_0_r.
  lia.
Qed.

Lemma proof_of_match_equations_safety_wit_4 : match_equations_safety_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_match_equations_safety_wit_4_split_goal_1.
  - Goal_apply proof_of_match_equations_safety_wit_4_split_goal_2.
Qed.

Lemma proof_of_match_equations_safety_wit_18_split_goal_1 : match_equations_safety_wit_18_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH13 a ltac:(lia)) as [[HA HAlower] HAupper].
  pose proof (PreH13 b ltac:(lia)) as [[HB HBlower] HBupper].
  pose proof (PreH13 (a + b) ltac:(lia)) as [[HC HClower] HCupper].
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_match_equations_safety_wit_18_split_goal_2 : match_equations_safety_wit_18_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH13 a ltac:(lia)) as [[HA HAlower] HAupper].
  pose proof (PreH13 b ltac:(lia)) as [[HB HBlower] HBupper].
  pose proof (PreH13 (a + b) ltac:(lia)) as [[HC HClower] HCupper].
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_match_equations_safety_wit_18 : match_equations_safety_wit_18.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_match_equations_safety_wit_18_split_goal_1.
  - Goal_apply proof_of_match_equations_safety_wit_18_split_goal_2.
Qed.

Lemma proof_of_match_equations_safety_wit_19_split_goal_1 : match_equations_safety_wit_19_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH13 a ltac:(lia)) as [[HA HAlower] HAupper].
  pose proof (PreH13 b ltac:(lia)) as [[HB HBlower] HBupper].
  pose proof (PreH13 (a + b) ltac:(lia)) as [[HC HClower] HCupper].
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_match_equations_safety_wit_19_split_goal_2 : match_equations_safety_wit_19_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH13 a ltac:(lia)) as [[HA HAlower] HAupper].
  pose proof (PreH13 b ltac:(lia)) as [[HB HBlower] HBupper].
  pose proof (PreH13 (a + b) ltac:(lia)) as [[HC HClower] HCupper].
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_match_equations_safety_wit_19 : match_equations_safety_wit_19.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_match_equations_safety_wit_19_split_goal_1.
  - Goal_apply proof_of_match_equations_safety_wit_19_split_goal_2.
Qed.

Lemma proof_of_match_equations_safety_wit_21_split_goal_1 : match_equations_safety_wit_21_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH13 a ltac:(lia)) as [[HA HAlower] HAupper].
  pose proof (PreH13 b ltac:(lia)) as [[HB HBlower] HBupper].
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_match_equations_safety_wit_21_split_goal_2 : match_equations_safety_wit_21_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH13 a ltac:(lia)) as [[HA HAlower] HAupper].
  pose proof (PreH13 b ltac:(lia)) as [[HB HBlower] HBupper].
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_match_equations_safety_wit_21 : match_equations_safety_wit_21.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_match_equations_safety_wit_21_split_goal_1.
  - Goal_apply proof_of_match_equations_safety_wit_21_split_goal_2.
Qed.

Lemma proof_of_match_equations_entail_wit_1_split_goal_1 : match_equations_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
Qed.

Lemma proof_of_match_equations_entail_wit_1_split_goal_2 : match_equations_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
Qed.

Lemma proof_of_match_equations_entail_wit_1 : match_equations_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_match_equations_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_match_equations_entail_wit_1_split_goal_2.
Qed.

Lemma proof_of_match_equations_entail_wit_2_1_split_goal_1 : match_equations_entail_wit_2_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  eapply table_extend_small__decimal_table_steps; eauto; lia.
Qed.

Lemma proof_of_match_equations_entail_wit_2_1_split_goal_2 : match_equations_entail_wit_2_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hten : i+1=10) by lia.
  rewrite Hten. change (((0 <= 1 /\ 1 < 10) /\ 0 <= 0) /\ 0 <= 9). lia.
Qed.

Lemma proof_of_match_equations_entail_wit_2_1_split_goal_3 : match_equations_entail_wit_2_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hfunctional : forall cost_pre,
    IntArray.seg cost_pre 0 (i+1) (q++(retval::nil)) ** IntArray.undef_seg cost_pre (i+1) 19999 |--
    EX q, “ (1 <= n) ” && “ (n <= 24) ” && “ (0 <= i+1) ” &&
    “ (i+1 <= 19999) ” && “ (Zlength q = i+1) ” &&
    “ ((10 <= i+1) -> (((0 <= (i+1) ÷ 10 /\ (i+1) ÷ 10 < i+1) /\ 0 <= (i+1) % 10) /\ (i+1) % 10 <= 9)) ” &&
    “ (forall j, 0 <= j < i+1 -> (DecimalCost j (Znth j q 0) /\ 2 <= Znth j q 0) /\ Znth j q 0 <= 7*(j+1)) ” &&
    IntArray.seg cost_pre 0 (i+1) q ** IntArray.undef_seg cost_pre (i+1) 19999).
  { intros cost_pre. Exists (q++(retval::nil)).
    split_pure_spatial.
    - cancel.
    - split_pures; dump_pre_spatial; try lia.
      + rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
      + intros _. apply div_bounds__decimal_table_steps; lia.
      + eapply table_extend_small__decimal_table_steps; eauto; lia.
  }
  rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
Qed.

Lemma proof_of_match_equations_entail_wit_2_1 : match_equations_entail_wit_2_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_match_equations_entail_wit_2_1_split_goal_1.
  - Goal_apply proof_of_match_equations_entail_wit_2_1_split_goal_2.
  - Goal_apply proof_of_match_equations_entail_wit_2_1_split_goal_3.
Qed.

Lemma proof_of_match_equations_entail_wit_2_2_split_goal_1 : match_equations_entail_wit_2_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite Z.sub_0_r, zdiv_equiv by lia.
  eapply table_extend_large__decimal_table_steps; eauto; try lia.
  - rewrite <- zdiv_equiv by lia. specialize (PreH11 ltac:(lia)). tauto.
  - rewrite <- Z.rem_mod_nonneg by lia. specialize (PreH11 ltac:(lia)). tauto.
  - rewrite <- Z.rem_mod_nonneg by lia. assumption.
Qed.

Lemma proof_of_match_equations_entail_wit_2_2_split_goal_2 : match_equations_entail_wit_2_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  apply div_bounds__decimal_table_steps; lia.
Qed.

Lemma proof_of_match_equations_entail_wit_2_2_split_goal_3 : match_equations_entail_wit_2_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hfunctional : forall cost_pre,
    IntArray.seg cost_pre 0 (i+1) (q++((Znth ((i ÷ 10)-0) q 0+retval)::nil)) ** IntArray.undef_seg cost_pre (i+1) 19999 |--
    EX q, “ (1 <= n) ” && “ (n <= 24) ” && “ (0 <= i+1) ” &&
    “ (i+1 <= 19999) ” && “ (Zlength q = i+1) ” &&
    “ ((10 <= i+1) -> (((0 <= (i+1) ÷ 10 /\ (i+1) ÷ 10 < i+1) /\ 0 <= (i+1) % 10) /\ (i+1) % 10 <= 9)) ” &&
    “ (forall j, 0 <= j < i+1 -> (DecimalCost j (Znth j q 0) /\ 2 <= Znth j q 0) /\ Znth j q 0 <= 7*(j+1)) ” &&
    IntArray.seg cost_pre 0 (i+1) q ** IntArray.undef_seg cost_pre (i+1) 19999).
  { intros cost_pre. Exists (q++((Znth ((i ÷ 10)-0) q 0+retval)::nil)).
    split_pure_spatial.
    - cancel.
    - split_pures; dump_pre_spatial; try lia.
      + rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
      + intros _. apply div_bounds__decimal_table_steps; lia.
      + rewrite Z.sub_0_r, zdiv_equiv by lia.
        eapply table_extend_large__decimal_table_steps; eauto; try lia.
        * rewrite <- zdiv_equiv by lia. specialize (PreH11 ltac:(lia)). tauto.
        * rewrite <- Z.rem_mod_nonneg by lia. specialize (PreH11 ltac:(lia)). tauto.
        * rewrite <- Z.rem_mod_nonneg by lia. assumption.
  }
  rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
Qed.

Lemma proof_of_match_equations_entail_wit_2_2 : match_equations_entail_wit_2_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_match_equations_entail_wit_2_2_split_goal_1.
  - Goal_apply proof_of_match_equations_entail_wit_2_2_split_goal_2.
  - Goal_apply proof_of_match_equations_entail_wit_2_2_split_goal_3.
Qed.

Lemma proof_of_match_equations_entail_wit_3 : match_equations_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia).
  replace i with 19999 in * by lia.
  Exists q.
  split_pure_spatial.
  - rewrite (IntArray.undef_seg_empty cost 19999).
    change (IntArray.full cost 19999 q ** emp |--
      IntArray.full cost 19999 q).
    cancel (IntArray.full cost 19999 q); LLM_pre_process ltac:(lia).
  - split_pures; dump_pre_spatial; try lia.
    + apply prefix_empty__invariant_boundaries.
    + exact PreH8.
Qed.

Lemma proof_of_match_equations_entail_wit_5_1_split_goal_1 : match_equations_entail_wit_5_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  eapply prefix_hit__counting_transitions; try eassumption; try lia.
  unfold MatchEquation. split; [lia|]. split; [lia|].
  exists (Znth a q 0), (Znth b q 0), (Znth (a+b) q 0).
  pose proof (PreH14 a ltac:(lia)) as [[Ha _] _].
  pose proof (PreH14 b ltac:(lia)) as [[Hb _] _].
  pose proof (PreH14 (a+b) ltac:(lia)) as [[Hab _] _].
  auto.
Qed.

Lemma proof_of_match_equations_entail_wit_5_1 : match_equations_entail_wit_5_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_match_equations_entail_wit_5_1_split_goal_1.
Qed.

Lemma proof_of_match_equations_entail_wit_5_2_split_goal_1 : match_equations_entail_wit_5_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  eapply prefix_miss__counting_transitions; try eassumption; try lia.
  pose proof (PreH14 a ltac:(lia)) as [[Ha _] _].
  pose proof (PreH14 b ltac:(lia)) as [[Hb _] _].
  pose proof (PreH14 (a+b) ltac:(lia)) as [[Hab _] _].
  intro Heq. apply PreH1.
  apply (proj1 (equation_from_table__counting_transitions n a b
    (Znth a q 0) (Znth b q 0) (Znth (a+b) q 0)
    ltac:(lia) ltac:(lia) Ha Hb Hab)). exact Heq.
Qed.

Lemma proof_of_match_equations_entail_wit_5_2 : match_equations_entail_wit_5_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_match_equations_entail_wit_5_2_split_goal_1.
Qed.

Lemma proof_of_match_equations_entail_wit_6_split_goal_1 : match_equations_entail_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  assert (b = 10000) by lia. subst b.
  apply prefix_row__invariant_boundaries; [lia|exact PreH11].
Qed.

Lemma proof_of_match_equations_entail_wit_6 : match_equations_entail_wit_6.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_match_equations_entail_wit_6_split_goal_1.
Qed.

Lemma proof_of_match_equations_return_wit_1_split_goal_1 : match_equations_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (a = 10000) by lia. subst a.
  destruct PreH9 as [solutions [Hnodup [Hmembers Hanswer]]].
  exists solutions. split; [exact Hnodup |]. split; [|exact Hanswer].
  intros aa bb. split.
  - intros Hin. apply Hmembers in Hin. tauto.
  - intros Hequation. apply Hmembers. split; [exact Hequation |].
    left. apply (match_equation_square__final_completeness n aa bb); assumption.
Qed.

Lemma proof_of_match_equations_return_wit_1 : match_equations_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_match_equations_return_wit_1_split_goal_1.
Qed.
