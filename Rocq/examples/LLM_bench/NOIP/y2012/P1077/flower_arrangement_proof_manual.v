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
From SimpleC.EE.LLM_bench.NOIP.y2012.P1077 Require Import flower_arrangement_c_program flower_arrangement_goal.
From SimpleC.EE.LLM_bench.NOIP.y2012.P1077 Require Import flower_arrangement_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2012.P1077.flower_arrangement_lib.
Local Open Scope sac.

Lemma proof_of_flower_arrangement_safety_wit_12_split_goal_1 : flower_arrangement_safety_wit_12_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH23 (j-k) ltac:(lia)) as [[Hlo Hhi] Heq].
  dump_pre_spatial. change (sum_2 + Znth (j-k) d 0 <= 2147483647). lia.
Qed.

Lemma proof_of_flower_arrangement_safety_wit_12_split_goal_2 : flower_arrangement_safety_wit_12_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH23 (j-k) ltac:(lia)) as [[Hlo Hhi] Heq].
  dump_pre_spatial. change (-2147483648 <= sum_2 + Znth (j-k) d 0). lia.
Qed.

Lemma proof_of_flower_arrangement_safety_wit_12 : flower_arrangement_safety_wit_12.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_flower_arrangement_safety_wit_12_split_goal_1.
  - Goal_apply proof_of_flower_arrangement_safety_wit_12_split_goal_2.
Qed.

Lemma proof_of_flower_arrangement_entail_wit_1_split_goal_1 : flower_arrangement_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold FlowerZeroPrefix. intros t Ht. lia.
Qed.

Lemma proof_of_flower_arrangement_entail_wit_1_split_goal_2 : flower_arrangement_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_flower_arrangement_entail_wit_1 : flower_arrangement_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_flower_arrangement_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_flower_arrangement_entail_wit_1_split_goal_2.
Qed.

Lemma proof_of_flower_arrangement_entail_wit_2_split_goal_1 : flower_arrangement_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold FlowerZeroPrefix in *. intros t Ht.
  destruct (Z_lt_dec t j) as [Hlt|Hlast].
  - rewrite app_Znth1 by lia. apply PreH12. lia.
  - assert (t = j) by lia. subst t.
    rewrite app_Znth2 by lia. rewrite PreH10.
    replace (j - j) with 0 by lia.
    apply Znth0_cons.
Qed.

Lemma proof_of_flower_arrangement_entail_wit_2 : flower_arrangement_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_flower_arrangement_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_flower_arrangement_entail_wit_3 : flower_arrangement_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Ej : j = m + 1) by lia.
  assert (Hlen : Zlength (replace_Znth 0 1 zeros_2) = Zlength zeros_2)
    by (destruct zeros_2; reflexivity).
  Exists (replace_Znth 0 1 zeros_2) 0 j.
  rewrite Ej.
  split_pure_spatial.
  - cancel.
    cancel ((&("i")) # Int |-> 0).
    cancel ((&("n")) # Int |-> n).
    cancel ((&("m")) # Int |-> m).
    cancel ((&("limits")) # Ptr |-> limits).
    cancel ((&("dp")) # Ptr |-> dp).
    cancel ((&("j")) # Int |-> (m + 1)).
  - split_pures; try (dump_pre_spatial; (assumption || lia)).
    dump_pre_spatial.
      unfold FlowerDPRange.
      intros t Ht. rewrite flower_count_empty__initialization.
      destruct (Z.eq_dec t 0) as [Et|Et].
      * subst t. rewrite Znth_replace_Znth_Same by lia.
        change (0 <= 1 < 1000007 /\ 1 = 1). lia.
      * rewrite Znth_replace_Znth_Diff by lia.
        rewrite PreH11 by lia.
        change (0 <= 0 < 1000007 /\ 0 = 0). lia.
Qed.

Lemma proof_of_flower_arrangement_entail_wit_4_split_goal_1 : flower_arrangement_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold FlowerDPRange. intros t Ht. lia.
Qed.

Lemma proof_of_flower_arrangement_entail_wit_4_split_goal_2 : flower_arrangement_entail_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold FlowerCapsBounded in PreH12.
  specialize (PreH12 i ltac:(lia)). lia.
Qed.

Lemma proof_of_flower_arrangement_entail_wit_4_split_goal_3 : flower_arrangement_entail_wit_4_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold FlowerCapsBounded in PreH12.
  specialize (PreH12 i ltac:(lia)). lia.
Qed.

Lemma proof_of_flower_arrangement_entail_wit_4 : flower_arrangement_entail_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_flower_arrangement_entail_wit_4_split_goal_1.
  - Goal_apply proof_of_flower_arrangement_entail_wit_4_split_goal_2.
  - Goal_apply proof_of_flower_arrangement_entail_wit_4_split_goal_3.
Qed.

Lemma proof_of_flower_arrangement_entail_wit_5_split_goal_1 : flower_arrangement_entail_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto);
  rewrite flower_contribution_zero__partial_convolution; cbn; lia.
Qed.

Lemma proof_of_flower_arrangement_entail_wit_5_split_goal_2 : flower_arrangement_entail_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto);
  rewrite flower_contribution_zero__partial_convolution; cbn; lia.
Qed.

Lemma proof_of_flower_arrangement_entail_wit_5_split_goal_3 : flower_arrangement_entail_wit_5_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto);
  rewrite flower_contribution_zero__partial_convolution; cbn; lia.
Qed.

Lemma proof_of_flower_arrangement_entail_wit_5_split_goal_4 : flower_arrangement_entail_wit_5_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto);
  rewrite flower_contribution_zero__partial_convolution; cbn; lia.
Qed.

Lemma proof_of_flower_arrangement_entail_wit_5_split_goal_5 : flower_arrangement_entail_wit_5_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto);
  rewrite flower_contribution_zero__partial_convolution; cbn; lia.
Qed.

Lemma proof_of_flower_arrangement_entail_wit_5_split_goal_6 : flower_arrangement_entail_wit_5_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto);
  rewrite flower_contribution_zero__partial_convolution; cbn; lia.
Qed.

Lemma proof_of_flower_arrangement_entail_wit_5_split_goal_7 : flower_arrangement_entail_wit_5_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto);
  rewrite flower_contribution_zero__partial_convolution; cbn; lia.
Qed.

Lemma proof_of_flower_arrangement_entail_wit_5 : flower_arrangement_entail_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_flower_arrangement_entail_wit_5_split_goal_1.
  - Goal_apply proof_of_flower_arrangement_entail_wit_5_split_goal_2.
  - Goal_apply proof_of_flower_arrangement_entail_wit_5_split_goal_3.
  - Goal_apply proof_of_flower_arrangement_entail_wit_5_split_goal_4.
  - Goal_apply proof_of_flower_arrangement_entail_wit_5_split_goal_5.
  - Goal_apply proof_of_flower_arrangement_entail_wit_5_split_goal_6.
  - Goal_apply proof_of_flower_arrangement_entail_wit_5_split_goal_7.
Qed.

Lemma proof_of_flower_arrangement_entail_wit_6_split_goal_1 : flower_arrangement_entail_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto);
  pose proof (flower_contribution_nonnegative__partial_convolution (sublist 0 i a) j (k+1) ltac:(lia)) as Hnonneg;
  apply (proj2 (Z.rem_bound_pos (FlowerContribution (sublist 0 i a) j (k+1)) 1000007 ltac:(lia) ltac:(lia))).
Qed.

Lemma proof_of_flower_arrangement_entail_wit_6_split_goal_2 : flower_arrangement_entail_wit_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto);
  pose proof (flower_contribution_nonnegative__partial_convolution (sublist 0 i a) j (k+1) ltac:(lia)) as Hnonneg;
  apply Z.rem_nonneg; lia.
Qed.

Lemma proof_of_flower_arrangement_entail_wit_6_split_goal_3 : flower_arrangement_entail_wit_6_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto);
  pose proof (PreH23 (j-k) ltac:(lia)) as [Hbound Hcell];
  rewrite PreH21, Hcell;
  apply flower_contribution_update__partial_convolution; lia.
Qed.

Lemma proof_of_flower_arrangement_entail_wit_6_split_goal_4 : flower_arrangement_entail_wit_6_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto);
  pose proof (PreH23 (j-k) ltac:(lia)) as [Hbound Hcell];
  rewrite PreH21, Hcell;
  apply flower_contribution_update__partial_convolution; lia.
Qed.

Lemma proof_of_flower_arrangement_entail_wit_6_split_goal_5 : flower_arrangement_entail_wit_6_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto);
  pose proof (PreH23 (j-k) ltac:(lia)) as [Hbound Hcell];
  rewrite PreH21, Hcell;
  apply flower_contribution_update__partial_convolution; lia.
Qed.

Lemma proof_of_flower_arrangement_entail_wit_6_split_goal_6 : flower_arrangement_entail_wit_6_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto);
  pose proof (PreH23 (j-k) ltac:(lia)) as [Hbound Hcell];
  rewrite PreH21, Hcell;
  apply flower_contribution_update__partial_convolution; lia.
Qed.

Lemma proof_of_flower_arrangement_entail_wit_6_split_goal_7 : flower_arrangement_entail_wit_6_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto);
  pose proof (PreH23 (j-k) ltac:(lia)) as [Hbound Hcell];
  rewrite PreH21, Hcell;
  apply flower_contribution_update__partial_convolution; lia.
Qed.

Lemma proof_of_flower_arrangement_entail_wit_6 : flower_arrangement_entail_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_flower_arrangement_entail_wit_6_split_goal_1.
  - Goal_apply proof_of_flower_arrangement_entail_wit_6_split_goal_2.
  - Goal_apply proof_of_flower_arrangement_entail_wit_6_split_goal_3.
  - Goal_apply proof_of_flower_arrangement_entail_wit_6_split_goal_4.
  - Goal_apply proof_of_flower_arrangement_entail_wit_6_split_goal_5.
  - Goal_apply proof_of_flower_arrangement_entail_wit_6_split_goal_6.
  - Goal_apply proof_of_flower_arrangement_entail_wit_6_split_goal_7.
Qed.

Lemma proof_of_flower_arrangement_entail_wit_7_1_split_goal_1 : flower_arrangement_entail_wit_7_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (j - 1 + 1) with j by lia.
  assert (Hk : k = Z.min cap j + 1).
  { rewrite Z.min_l by lia. lia. }
  assert (Hcount : FlowerCount (sublist 0 (i + 1) a) j =
    FlowerContribution (sublist 0 i a) j k).
  { rewrite flower_prefix_snoc__bounded_count_updates by lia.
    rewrite <- PreH11.
    rewrite flower_count_snoc__bounded_count_updates by lia.
    rewrite Hk. reflexivity. }
  eapply flower_dp_write_new__range_update.
  - lia.
  - lia.
  - lia.
  - rewrite Hcount. exact PreH21.
  - exact PreH24.
Qed.

Lemma proof_of_flower_arrangement_entail_wit_7_1_split_goal_2 : flower_arrangement_entail_wit_7_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold FlowerDPRange in *. intros t Ht.
  rewrite Znth_replace_Znth_Diff by lia.
  apply PreH23. lia.
Qed.

Lemma proof_of_flower_arrangement_entail_wit_7_1 : flower_arrangement_entail_wit_7_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_flower_arrangement_entail_wit_7_1_split_goal_1.
  - Goal_apply proof_of_flower_arrangement_entail_wit_7_1_split_goal_2.
Qed.

Lemma proof_of_flower_arrangement_entail_wit_7_2_split_goal_1 : flower_arrangement_entail_wit_7_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (j - 1 + 1) with j by lia.
  assert (Hk : k = Z.min cap j + 1).
  { rewrite Z.min_r by lia. lia. }
  assert (Hcount : FlowerCount (sublist 0 (i + 1) a) j =
    FlowerContribution (sublist 0 i a) j k).
  { rewrite flower_prefix_snoc__bounded_count_updates by lia.
    rewrite <- PreH12.
    rewrite flower_count_snoc__bounded_count_updates by lia.
    rewrite Hk. reflexivity. }
  eapply flower_dp_write_new__range_update.
  - lia.
  - lia.
  - lia.
  - rewrite Hcount. exact PreH22.
  - exact PreH25.
Qed.

Lemma proof_of_flower_arrangement_entail_wit_7_2_split_goal_2 : flower_arrangement_entail_wit_7_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold FlowerDPRange in *. intros t Ht.
  rewrite Znth_replace_Znth_Diff by lia.
  apply PreH24. lia.
Qed.

Lemma proof_of_flower_arrangement_entail_wit_7_2 : flower_arrangement_entail_wit_7_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_flower_arrangement_entail_wit_7_2_split_goal_1.
  - Goal_apply proof_of_flower_arrangement_entail_wit_7_2_split_goal_2.
Qed.

Lemma proof_of_flower_arrangement_entail_wit_8_split_goal_1 : flower_arrangement_entail_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Ej : j = 0) by lia. subst j.
  assert (Hnonnegative : forall t, 0 <= t < Zlength a -> 0 <= Znth t a 0).
  { intros t Ht. exact (proj1 (PreH15 t Ht)). }
  pose proof (prefix_nonnegative__control_and_return a i ltac:(lia) Hnonnegative) as Hold.
  pose proof (prefix_nonnegative__control_and_return a (i + 1) ltac:(lia) Hnonnegative) as Hnew.
  pose proof (flower_count_zero__control_and_return _ Hold) as Eold.
  pose proof (flower_count_zero__control_and_return _ Hnew) as Enew.
  unfold FlowerDPRange in *.
  intros t Ht. destruct (Z.eq_dec t 0) as [Et | Et].
  - subst t. specialize (PreH16 0 ltac:(lia)).
    rewrite Eold in PreH16. rewrite Enew. exact PreH16.
  - apply PreH17. lia.
Qed.

Lemma proof_of_flower_arrangement_entail_wit_8 : flower_arrangement_entail_wit_8.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_flower_arrangement_entail_wit_8_split_goal_1.
Qed.

Lemma proof_of_flower_arrangement_return_wit_1_split_goal_1 : flower_arrangement_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (i = n) by lia.
  subst i.
  rewrite sublist_self in PreH13 by lia.
  unfold FlowerDPRange in PreH13.
  exact (proj2 (PreH13 m ltac:(lia))).
Qed.

Lemma proof_of_flower_arrangement_return_wit_1 : flower_arrangement_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_flower_arrangement_return_wit_1_split_goal_1.
Qed.
