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
From SimpleC.EE.LLM_bench.NOIP.y2012.P1083 Require Import classroom_borrowing_goal.
From SimpleC.EE.LLM_bench.NOIP.y2012.P1083 Require Import classroom_borrowing_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2012.P1083.classroom_borrowing_lib.
Local Open Scope sac.

Lemma proof_of_can_accept_orders_safety_wit_6_split_goal_1 : can_accept_orders_safety_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH20 s ltac:(lia)) as Hbound.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_can_accept_orders_safety_wit_6_split_goal_2 : can_accept_orders_safety_wit_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH20 s ltac:(lia)) as Hbound.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_can_accept_orders_safety_wit_6 : can_accept_orders_safety_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_can_accept_orders_safety_wit_6_split_goal_1.
  - Goal_apply proof_of_can_accept_orders_safety_wit_6_split_goal_2.
Qed.

Lemma proof_of_can_accept_orders_safety_wit_7_split_goal_1 : can_accept_orders_safety_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH20 t ltac:(lia)) as Hbound.
  dump_pre_spatial.
  rewrite Znth_replace_Znth_Diff by lia.
  lia.
Qed.

Lemma proof_of_can_accept_orders_safety_wit_7_split_goal_2 : can_accept_orders_safety_wit_7_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH20 t ltac:(lia)) as Hbound.
  dump_pre_spatial.
  rewrite Znth_replace_Znth_Diff by lia.
  lia.
Qed.

Lemma proof_of_can_accept_orders_safety_wit_7 : can_accept_orders_safety_wit_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_can_accept_orders_safety_wit_7_split_goal_1.
  - Goal_apply proof_of_can_accept_orders_safety_wit_7_split_goal_2.
Qed.

Lemma proof_of_can_accept_orders_safety_wit_12_split_goal_1 : can_accept_orders_safety_wit_12_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH18 i ltac:(lia)) as Hbound.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_can_accept_orders_safety_wit_12_split_goal_2 : can_accept_orders_safety_wit_12_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH18 i ltac:(lia)) as Hbound.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_can_accept_orders_safety_wit_12 : can_accept_orders_safety_wit_12.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_can_accept_orders_safety_wit_12_split_goal_1.
  - Goal_apply proof_of_can_accept_orders_safety_wit_12_split_goal_2.
Qed.

Lemma proof_of_can_accept_orders_entail_wit_1_split_goal_1 : can_accept_orders_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold ZeroPrefix. intros day Hday. lia.
Qed.

Lemma proof_of_can_accept_orders_entail_wit_1_split_goal_2 : can_accept_orders_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_can_accept_orders_entail_wit_1 : can_accept_orders_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_can_accept_orders_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_can_accept_orders_entail_wit_1_split_goal_2.
Qed.

Lemma proof_of_can_accept_orders_entail_wit_2_split_goal_1 : can_accept_orders_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold ZeroPrefix in *. intros day Hday.
  destruct (Z_lt_ge_dec day i) as [Hlt|Hge].
  - rewrite app_Znth1 by lia. apply PreH12. lia.
  - assert (day = i) by lia. subst day.
    rewrite app_Znth2 by lia.
    rewrite PreH11. replace (i - i) with 0 by lia.
    reflexivity.
Qed.

Lemma proof_of_can_accept_orders_entail_wit_2_split_goal_2 : can_accept_orders_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
Qed.

Lemma proof_of_can_accept_orders_entail_wit_2 : can_accept_orders_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_can_accept_orders_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_can_accept_orders_entail_wit_2_split_goal_2.
Qed.

Lemma proof_of_can_accept_orders_entail_wit_3_split_goal_1 : can_accept_orders_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold DifferenceBuilt. intros day Hday.
  unfold ZeroPrefix in PreH12.
  rewrite PreH12 by lia.
  rewrite classroom_difference_empty__scratch_init.
  split; lia.
Qed.

Lemma proof_of_can_accept_orders_entail_wit_3 : can_accept_orders_entail_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_can_accept_orders_entail_wit_3_split_goal_1.
Qed.

Lemma proof_of_can_accept_orders_entail_wit_4_split_goal_1 : can_accept_orders_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold Pre in PreH8.
  destruct PreH8 as (_ & _ & _ & _ & _ & _ & _ & Hrequests).
  specialize (Hrequests k ltac:(lia)). lia.
Qed.

Lemma proof_of_can_accept_orders_entail_wit_4_split_goal_2 : can_accept_orders_entail_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold Pre in PreH8.
  destruct PreH8 as (_ & _ & _ & _ & _ & _ & _ & Hrequests).
  specialize (Hrequests k ltac:(lia)). lia.
Qed.

Lemma proof_of_can_accept_orders_entail_wit_4_split_goal_3 : can_accept_orders_entail_wit_4_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold Pre in PreH8.
  destruct PreH8 as (_ & _ & _ & _ & _ & _ & _ & Hrequests).
  specialize (Hrequests k ltac:(lia)). lia.
Qed.

Lemma proof_of_can_accept_orders_entail_wit_4_split_goal_4 : can_accept_orders_entail_wit_4_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold Pre in PreH8.
  destruct PreH8 as (_ & _ & _ & _ & _ & _ & _ & Hrequests).
  specialize (Hrequests k ltac:(lia)). lia.
Qed.

Lemma proof_of_can_accept_orders_entail_wit_4_split_goal_5 : can_accept_orders_entail_wit_4_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold Pre in PreH8.
  destruct PreH8 as (_ & _ & _ & _ & _ & _ & _ & Hrequests).
  specialize (Hrequests k ltac:(lia)). lia.
Qed.

Lemma proof_of_can_accept_orders_entail_wit_4 : can_accept_orders_entail_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_can_accept_orders_entail_wit_4_split_goal_1.
  - Goal_apply proof_of_can_accept_orders_entail_wit_4_split_goal_2.
  - Goal_apply proof_of_can_accept_orders_entail_wit_4_split_goal_3.
  - Goal_apply proof_of_can_accept_orders_entail_wit_4_split_goal_4.
  - Goal_apply proof_of_can_accept_orders_entail_wit_4_split_goal_5.
Qed.

Lemma proof_of_can_accept_orders_entail_wit_5_split_goal_1 : can_accept_orders_entail_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply classroom_difference_build_step__difference_step; eauto; lia.
Qed.

Lemma proof_of_can_accept_orders_entail_wit_5_split_goal_2 : can_accept_orders_entail_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Zlength_replace_Znth.
  assumption.
Qed.

Lemma proof_of_can_accept_orders_entail_wit_5 : can_accept_orders_entail_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_can_accept_orders_entail_wit_5_split_goal_1.
  - Goal_apply proof_of_can_accept_orders_entail_wit_5_split_goal_2.
Qed.

Lemma proof_of_can_accept_orders_entail_wit_6_split_goal_1 : can_accept_orders_entail_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (k = count) by lia.
  subst k. exact PreH13.
Qed.

Lemma proof_of_can_accept_orders_entail_wit_6_split_goal_2 : can_accept_orders_entail_wit_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold DaysChecked. intros day Hday. lia.
Qed.

Lemma proof_of_can_accept_orders_entail_wit_6 : can_accept_orders_entail_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_can_accept_orders_entail_wit_6_split_goal_1.
  - Goal_apply proof_of_can_accept_orders_entail_wit_6_split_goal_2.
Qed.

Lemma proof_of_can_accept_orders_entail_wit_7_split_goal_1 : can_accept_orders_entail_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (classroom_current_step__scan_transition n m rs ds ss es
    diff count i current PreH9 PreH7 PreH8 PreH10 PreH11
    PreH19 PreH15 PreH16) as Hstep.
  unfold DaysChecked in *.
  intros day Hday.
  destruct (Z.eq_dec day i) as [Heq|Hneq].
  - subst day. lia.
  - apply PreH17. lia.
Qed.

Lemma proof_of_can_accept_orders_entail_wit_7_split_goal_2 : can_accept_orders_entail_wit_7_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (classroom_current_step__scan_transition n m rs ds ss es
    diff count i current PreH9 PreH7 PreH8 PreH10 PreH11
    PreH19 PreH15 PreH16) as Hstep.
  replace (i + 1 - 1) with i by lia. exact Hstep.
Qed.

Lemma proof_of_can_accept_orders_entail_wit_7_split_goal_3 : can_accept_orders_entail_wit_7_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH9 as (_ & _ & _ & _ & _ & _ & Hrooms & _).
  specialize (Hrooms i ltac:(lia)). lia.
Qed.

Lemma proof_of_can_accept_orders_entail_wit_7_split_goal_4 : can_accept_orders_entail_wit_7_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (classroom_current_step__scan_transition n m rs ds ss es
    diff count i current PreH9 PreH7 PreH8 PreH10 PreH11
    PreH19 PreH15 PreH16) as Hstep.
  rewrite Hstep.
  apply classroom_demand_nonnegative__scan_core; [exact PreH7|].
  intros j Hj.
  destruct PreH9 as (_ & _ & _ & _ & _ & _ & _ & Hrequests).
  specialize (Hrequests j ltac:(lia)). tauto.
Qed.

Lemma proof_of_can_accept_orders_entail_wit_7 : can_accept_orders_entail_wit_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_can_accept_orders_entail_wit_7_split_goal_1.
  - Goal_apply proof_of_can_accept_orders_entail_wit_7_split_goal_2.
  - Goal_apply proof_of_can_accept_orders_entail_wit_7_split_goal_3.
  - Goal_apply proof_of_can_accept_orders_entail_wit_7_split_goal_4.
Qed.

Lemma proof_of_can_accept_orders_return_wit_1_split_goal_1 : can_accept_orders_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hfit : OrdersFit rs ds ss es count).
  {
    pose proof PreH8 as HP.
    unfold Pre in HP.
    destruct HP as (_ & _ & Hlen & _).
    unfold OrdersFit.
    intros day Hday.
    apply PreH16. lia.
  }
  tauto.
Qed.

Lemma proof_of_can_accept_orders_return_wit_1 : can_accept_orders_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_can_accept_orders_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_can_accept_orders_return_wit_2_split_goal_1 : can_accept_orders_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hnot : ~ OrdersFit rs ds ss es count).
  {
    pose proof PreH9 as HP.
    unfold Pre in HP.
    destruct HP as (_ & _ & Hlen & _ & _ & _ & _ & Hreq).
    assert (Hintervals : forall j, 0 <= j < count ->
      0 <= Znth j ss 0 /\ Znth j ss 0 < Znth j es 0).
    {
      intros j Hj.
      specialize (Hreq j ltac:(lia)). tauto.
    }
    pose proof (classroom_demand_difference_step__scan_core
      ds ss es count i PreH7 PreH10 Hintervals) as Hstep.
    pose proof (PreH19 i ltac:(lia)) as [_ Hdiff].
    assert (Hcur : current =
      if Z.eq_dec i 0 then 0 else ClassroomDemand ds ss es count (i-1)).
    {
      destruct (Z.eq_dec i 0) as [Hz | Hz].
      - apply PreH15. exact Hz.
      - apply PreH16. lia.
    }
    intro Hfit.
    unfold OrdersFit in Hfit.
    specialize (Hfit i ltac:(lia)). lia.
  }
  tauto.
Qed.

Lemma proof_of_can_accept_orders_return_wit_2 : can_accept_orders_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_can_accept_orders_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_first_rejected_order_safety_wit_5_split_goal_1 : first_rejected_order_safety_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try dump_pre_spatial.
  pose proof (classroom_half_bounds__binary_control (rejected - accepted) ltac:(lia)) as Hhalf.
  lia || int_auto.
Qed.

Lemma proof_of_first_rejected_order_safety_wit_5_split_goal_2 : first_rejected_order_safety_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try dump_pre_spatial.
  pose proof (classroom_half_bounds__binary_control (rejected - accepted) ltac:(lia)) as Hhalf.
  lia || int_auto.
Qed.

Lemma proof_of_first_rejected_order_safety_wit_5 : first_rejected_order_safety_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_first_rejected_order_safety_wit_5_split_goal_1.
  - Goal_apply proof_of_first_rejected_order_safety_wit_5_split_goal_2.
Qed.

Lemma proof_of_first_rejected_order_entail_wit_1_split_goal_1 : first_rejected_order_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try (unfold OrdersFit; intros day Hday).
  unfold ClassroomDemand.
  rewrite SumLib.ZRange.sum_Z_range_empty by lia.
  unfold Pre in PreH5.
  destruct PreH5 as [Hn [Hm [Hrs [Hds [Hss [Hes [Hrooms Hrequests]]]]]]].
  specialize (Hrooms day ltac:(lia)).
  lia.
Qed.

Lemma proof_of_first_rejected_order_entail_wit_1 : first_rejected_order_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_first_rejected_order_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_first_rejected_order_entail_wit_2_1_split_goal_1 : first_rejected_order_entail_wit_2_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try dump_pre_spatial.
  pose proof (classroom_half_bounds__binary_control (rejected - accepted) ltac:(lia)) as Hhalf.
  lia || int_auto.
Qed.

Lemma proof_of_first_rejected_order_entail_wit_2_1_split_goal_2 : first_rejected_order_entail_wit_2_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try dump_pre_spatial.
  pose proof (classroom_half_bounds__binary_control (rejected - accepted) ltac:(lia)) as Hhalf.
  lia || int_auto.
Qed.

Lemma proof_of_first_rejected_order_entail_wit_2_1 : first_rejected_order_entail_wit_2_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_first_rejected_order_entail_wit_2_1_split_goal_1.
  - Goal_apply proof_of_first_rejected_order_entail_wit_2_1_split_goal_2.
Qed.

Lemma proof_of_first_rejected_order_entail_wit_2_2_split_goal_1 : first_rejected_order_entail_wit_2_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try dump_pre_spatial.
  pose proof (classroom_half_bounds__binary_control (rejected - accepted) ltac:(lia)) as Hhalf.
  lia || int_auto.
Qed.

Lemma proof_of_first_rejected_order_entail_wit_2_2_split_goal_2 : first_rejected_order_entail_wit_2_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try dump_pre_spatial.
  pose proof (classroom_half_bounds__binary_control (rejected - accepted) ltac:(lia)) as Hhalf.
  lia || int_auto.
Qed.

Lemma proof_of_first_rejected_order_entail_wit_2_2 : first_rejected_order_entail_wit_2_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_first_rejected_order_entail_wit_2_2_split_goal_1.
  - Goal_apply proof_of_first_rejected_order_entail_wit_2_2_split_goal_2.
Qed.

Lemma proof_of_first_rejected_order_return_wit_1_split_goal_1 : first_rejected_order_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold Pre in PreH6.
  destruct PreH6 as [Hn [Hm [Hrs [Hds [Hss [Hes [Hrooms Hrequests]]]]]]].
  unfold Spec.
  right.
  unfold MaxMinLib.MaxMin.min_value_of_subset, MaxMinLib.MaxMin.min_object_of_subset.
  exists rejected.
  split; [split | reflexivity].
  - split; [lia | exact PreH11].
  - intros q [Hq Hreject].
    simpl in *.
    destruct (Z_le_gt_dec rejected q) as [Hle | Hlt]; [exact Hle |].
    exfalso.
    apply Hreject.
    unfold OrdersFit.
    intros day Hday.
    eapply Z.le_trans with (m := ClassroomDemand ds ss es accepted day).
    + apply classroom_demand_prefix_mono__binary_final.
      * lia.
      * intros j Hj.
        specialize (Hrequests j ltac:(lia)).
        lia.
    + apply PreH10.
      exact Hday.
Qed.

Lemma proof_of_first_rejected_order_return_wit_1 : first_rejected_order_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_first_rejected_order_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_first_rejected_order_return_wit_2_split_goal_1 : first_rejected_order_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold Pre in PreH5.
  destruct PreH5 as [Hn [Hm [Hrs [Hds [Hss [Hes [Hrooms Hrequests]]]]]]].
  unfold Spec.
  left.
  split; [reflexivity |].
  rewrite Hds.
  apply PreH3.
  lia.
Qed.

Lemma proof_of_first_rejected_order_return_wit_2 : first_rejected_order_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_first_rejected_order_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_first_rejected_order_partial_solve_wit_2_pure_split_goal_1 : first_rejected_order_partial_solve_wit_2_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try dump_pre_spatial.
  pose proof (classroom_half_bounds__binary_control (rejected - accepted) ltac:(lia)) as Hhalf.
  lia || int_auto.
Qed.

Lemma proof_of_first_rejected_order_partial_solve_wit_2_pure_split_goal_2 : first_rejected_order_partial_solve_wit_2_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try dump_pre_spatial.
  pose proof (classroom_half_bounds__binary_control (rejected - accepted) ltac:(lia)) as Hhalf.
  lia || int_auto.
Qed.

Lemma proof_of_first_rejected_order_partial_solve_wit_2_pure : first_rejected_order_partial_solve_wit_2_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_first_rejected_order_partial_solve_wit_2_pure_split_goal_1.
  - Goal_apply proof_of_first_rejected_order_partial_solve_wit_2_pure_split_goal_2.
Qed.
