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
From SimpleC.EE.LLM_bench.NOIP.y2026.P18116 Require Import brave_goal.
From SimpleC.EE.LLM_bench.NOIP.y2026.P18116 Require Import brave_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2026.P18116.brave_lib.
Local Open Scope sac.

Lemma proof_of_prepare_dungeon_safety_wit_5_split_goal_1 : prepare_dungeon_safety_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : DungeonSums _ _ _ _ _ _ |- _ =>
    destruct H as (Ha & Hp & Hr & Hl & Hattack & Hz & Hprefix & Hreq)
  end.
  pose proof (Hattack i ltac:(lia)) as Hai.
  pose proof (Hprefix (i-1) ltac:(lia)) as Hprev.
  repeat rewrite Znth_replace_Znth_Same by lia.
  repeat rewrite Znth_replace_Znth_Diff by lia.
  lia.
Qed.

Lemma proof_of_prepare_dungeon_safety_wit_5_split_goal_2 : prepare_dungeon_safety_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : DungeonSums _ _ _ _ _ _ |- _ =>
    destruct H as (Ha & Hp & Hr & Hl & Hattack & Hz & Hprefix & Hreq)
  end.
  pose proof (Hattack i ltac:(lia)) as Hai.
  pose proof (Hprefix (i-1) ltac:(lia)) as Hprev.
  repeat rewrite Znth_replace_Znth_Same by lia.
  repeat rewrite Znth_replace_Znth_Diff by lia.
  lia.
Qed.

Lemma proof_of_prepare_dungeon_safety_wit_5 : prepare_dungeon_safety_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_prepare_dungeon_safety_wit_5_split_goal_1.
  - Goal_apply proof_of_prepare_dungeon_safety_wit_5_split_goal_2.
Qed.

Lemma proof_of_prepare_dungeon_safety_wit_8_split_goal_1 : prepare_dungeon_safety_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : DungeonSums _ _ _ _ _ _ |- _ =>
    destruct H as (Ha & Hp & Hr & Hl & Hattack & Hz & Hprefix & Hreq)
  end.
  pose proof (Hattack i ltac:(lia)) as Hai.
  pose proof (Hprefix (i-1) ltac:(lia)) as Hprev.
  repeat rewrite Znth_replace_Znth_Same by lia.
  repeat rewrite Znth_replace_Znth_Diff by lia.
  lia.
Qed.

Lemma proof_of_prepare_dungeon_safety_wit_8_split_goal_2 : prepare_dungeon_safety_wit_8_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : DungeonSums _ _ _ _ _ _ |- _ =>
    destruct H as (Ha & Hp & Hr & Hl & Hattack & Hz & Hprefix & Hreq)
  end.
  pose proof (Hattack i ltac:(lia)) as Hai.
  pose proof (Hprefix (i-1) ltac:(lia)) as Hprev.
  repeat rewrite Znth_replace_Znth_Same by lia.
  repeat rewrite Znth_replace_Znth_Diff by lia.
  lia.
Qed.

Lemma proof_of_prepare_dungeon_safety_wit_8 : prepare_dungeon_safety_wit_8.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_prepare_dungeon_safety_wit_8_split_goal_1.
  - Goal_apply proof_of_prepare_dungeon_safety_wit_8_split_goal_2.
Qed.

Lemma proof_of_prepare_dungeon_safety_wit_11_split_goal_1 : prepare_dungeon_safety_wit_11_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : DungeonSums _ _ _ _ _ _ |- _ =>
    destruct H as (Ha & Hp & Hr & Hl & Hattack & Hz & Hprefix & Hreq)
  end.
  pose proof (Hattack i ltac:(lia)) as Hai.
  pose proof (Hprefix (i-1) ltac:(lia)) as Hprev.
  repeat rewrite Znth_replace_Znth_Same by lia.
  repeat rewrite Znth_replace_Znth_Diff by lia.
  lia.
Qed.

Lemma proof_of_prepare_dungeon_safety_wit_11_split_goal_2 : prepare_dungeon_safety_wit_11_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : DungeonSums _ _ _ _ _ _ |- _ =>
    destruct H as (Ha & Hp & Hr & Hl & Hattack & Hz & Hprefix & Hreq)
  end.
  pose proof (Hattack i ltac:(lia)) as Hai.
  pose proof (Hprefix (i-1) ltac:(lia)) as Hprev.
  repeat rewrite Znth_replace_Znth_Same by lia.
  repeat rewrite Znth_replace_Znth_Diff by lia.
  lia.
Qed.

Lemma proof_of_prepare_dungeon_safety_wit_11 : prepare_dungeon_safety_wit_11.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_prepare_dungeon_safety_wit_11_split_goal_1.
  - Goal_apply proof_of_prepare_dungeon_safety_wit_11_split_goal_2.
Qed.

Lemma proof_of_prepare_dungeon_entail_wit_1_split_goal_1 : prepare_dungeon_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply attack_max_init__prefix_tables.
Qed.

Lemma proof_of_prepare_dungeon_entail_wit_1_split_goal_2 : prepare_dungeon_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold DungeonSums. rewrite Zlength_replace_Znth.
  split; [exact PreH3|]. split; [exact PreH4|].
  split; [exact PreH5|]. split; [exact PreH6|].
  split; [exact PreH10|]. split.
  - rewrite Znth_replace_Znth_Same by lia. reflexivity.
  - split.
    + intros k Hk. assert (k=0) by lia. subst k.
    rewrite Znth_replace_Znth_Same by lia.
    rewrite Zsublist_nil by lia. change (0=0 /\ 0<=0<=0). lia.
    + intros k Hk. lia.
Qed.

Lemma proof_of_prepare_dungeon_entail_wit_1 : prepare_dungeon_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_prepare_dungeon_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_prepare_dungeon_entail_wit_1_split_goal_2.
Qed.

Lemma proof_of_prepare_dungeon_entail_wit_2_1_split_goal_1 : prepare_dungeon_entail_wit_2_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply attack_max_new__prefix_tables; eauto; lia.
Qed.

Lemma proof_of_prepare_dungeon_entail_wit_2_1_split_goal_2 : prepare_dungeon_entail_wit_2_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof PreH9 as Hlen.
  destruct Hlen as (Ha & Hp & Hr & Hl & Hrest).
  rewrite Znth_replace_Znth_Diff by lia.
  rewrite Znth_replace_Znth_Same by lia.
  replace (Znth i a 0 + (Znth (i-1) p 0 + Znth i a 0))
    with (Znth (i-1) p 0 + 2*Znth i a 0) by lia.
  apply dungeon_sums_step__prefix_tables; auto; lia.
Qed.

Lemma proof_of_prepare_dungeon_entail_wit_2_1_split_goal_3 : prepare_dungeon_entail_wit_2_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH9 as (_ & _ & _ & _ & Hattack & _).
  specialize (Hattack i ltac:(lia)). lia.
Qed.

Lemma proof_of_prepare_dungeon_entail_wit_2_1 : prepare_dungeon_entail_wit_2_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_prepare_dungeon_entail_wit_2_1_split_goal_1.
  - Goal_apply proof_of_prepare_dungeon_entail_wit_2_1_split_goal_2.
  - Goal_apply proof_of_prepare_dungeon_entail_wit_2_1_split_goal_3.
Qed.

Lemma proof_of_prepare_dungeon_entail_wit_2_2_split_goal_1 : prepare_dungeon_entail_wit_2_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply attack_max_old__prefix_tables; eauto; lia.
Qed.

Lemma proof_of_prepare_dungeon_entail_wit_2_2_split_goal_2 : prepare_dungeon_entail_wit_2_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof PreH9 as Hlen.
  destruct Hlen as (Ha & Hp & Hr & Hl & Hrest).
  rewrite Znth_replace_Znth_Diff by lia.
  rewrite Znth_replace_Znth_Same by lia.
  replace (Znth i a 0 + (Znth (i-1) p 0 + Znth i a 0))
    with (Znth (i-1) p 0 + 2*Znth i a 0) by lia.
  apply dungeon_sums_step__prefix_tables; auto; lia.
Qed.

Lemma proof_of_prepare_dungeon_entail_wit_2_2 : prepare_dungeon_entail_wit_2_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_prepare_dungeon_entail_wit_2_2_split_goal_1.
  - Goal_apply proof_of_prepare_dungeon_entail_wit_2_2_split_goal_2.
Qed.

Lemma proof_of_prepare_dungeon_entail_wit_3_split_goal_1 : prepare_dungeon_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold RightSkyline. split.
  - intros; lia.
  - split; intros; lia.
Qed.

Lemma proof_of_prepare_dungeon_entail_wit_3_split_goal_2 : prepare_dungeon_entail_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH8 as (_ & _ & Hr & _).
  unfold RightGreater. split; [exact Hr|].
  split; [exact PreH14|]. intros j Hj. lia.
Qed.

Lemma proof_of_prepare_dungeon_entail_wit_3_split_goal_3 : prepare_dungeon_entail_wit_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold DungeonSums in PreH8. tauto.
Qed.

Lemma proof_of_prepare_dungeon_entail_wit_3_split_goal_4 : prepare_dungeon_entail_wit_3_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold DungeonSums in PreH8. tauto.
Qed.

Lemma proof_of_prepare_dungeon_entail_wit_3_split_goal_5 : prepare_dungeon_entail_wit_3_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold DungeonSums in PreH8. tauto.
Qed.

Lemma proof_of_prepare_dungeon_entail_wit_3_split_goal_6 : prepare_dungeon_entail_wit_3_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH8 as (_ & _ & _ & _ & Hattack & _).
  pose proof (Hattack 1 ltac:(lia)) as Hpositive.
  unfold AttackMaximum, MaxMinLib.MaxMin.max_value_of_subset, MaxMinLib.MaxMin.max_object_of_subset in PreH9.
  destruct PreH9 as (j & [Hj Hmax] & Hvalue).
  specialize (Hmax 1 ltac:(change (0<=1<i); lia)).
  change (Znth 1 a 0 <= (if Z.eq_dec j 0 then 0 else Znth j a 0)) in Hmax. lia.
Qed.

Lemma proof_of_prepare_dungeon_entail_wit_3_split_goal_7 : prepare_dungeon_entail_wit_3_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (n+1) with i by lia. exact PreH9.
Qed.

Lemma proof_of_prepare_dungeon_entail_wit_3_split_goal_8 : prepare_dungeon_entail_wit_3_split_goal_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (n+1) with i by lia. exact PreH8.
Qed.

Lemma proof_of_prepare_dungeon_entail_wit_3 : prepare_dungeon_entail_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_prepare_dungeon_entail_wit_3_split_goal_1.
  - Goal_apply proof_of_prepare_dungeon_entail_wit_3_split_goal_2.
  - Goal_apply proof_of_prepare_dungeon_entail_wit_3_split_goal_3.
  - Goal_apply proof_of_prepare_dungeon_entail_wit_3_split_goal_4.
  - Goal_apply proof_of_prepare_dungeon_entail_wit_3_split_goal_5.
  - Goal_apply proof_of_prepare_dungeon_entail_wit_3_split_goal_6.
  - Goal_apply proof_of_prepare_dungeon_entail_wit_3_split_goal_7.
  - Goal_apply proof_of_prepare_dungeon_entail_wit_3_split_goal_8.
Qed.

Lemma proof_of_prepare_dungeon_entail_wit_4_split_goal_1 : prepare_dungeon_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  eapply cap_weaken__right_skyline; [eassumption|].
  match goal with H : DungeonSums _ _ _ _ _ _ |- _ =>
    destruct H as [_ [_ [_ [_ [_ [_ [_ Hreq]]]]]]];
    pose proof (Hreq i ltac:(lia)) as Hnum; lia
  end.
Qed.

Lemma proof_of_prepare_dungeon_entail_wit_4 : prepare_dungeon_entail_wit_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_prepare_dungeon_entail_wit_4_split_goal_1.
Qed.

Lemma proof_of_prepare_dungeon_entail_wit_5_split_goal_1 : prepare_dungeon_entail_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  match goal with H : RightSkyline _ _ _ _ _ _ |- _ =>
    destruct H as [Hb _]; pose proof (Hb (top-1-1) ltac:(lia)); lia
  end.
Qed.

Lemma proof_of_prepare_dungeon_entail_wit_5_split_goal_2 : prepare_dungeon_entail_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  eapply pop__right_skyline; [eassumption|lia|assumption].
Qed.

Lemma proof_of_prepare_dungeon_entail_wit_5 : prepare_dungeon_entail_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_prepare_dungeon_entail_wit_5_split_goal_1.
  - Goal_apply proof_of_prepare_dungeon_entail_wit_5_split_goal_2.
Qed.

Lemma proof_of_prepare_dungeon_entail_wit_6_1_split_goal_1 : prepare_dungeon_entail_wit_6_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  replace (0 + 1 - 1) with 0 by lia.
  rewrite Znth_replace_Znth_Same by lia. lia.
Qed.

Lemma proof_of_prepare_dungeon_entail_wit_6_1_split_goal_2 : prepare_dungeon_entail_wit_6_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  subst top.
  eapply push__right_skyline; [eassumption|lia|lia|left; reflexivity].
Qed.

Lemma proof_of_prepare_dungeon_entail_wit_6_1_split_goal_3 : prepare_dungeon_entail_wit_6_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  eapply greater_update__right_skyline; [eassumption|lia|lia|lia|].
  intros j Hj.
  match goal with H : RightSkyline _ _ _ _ _ _ |- _ =>
    destruct H as [_ [_ Hc]]; destruct (Hc j ltac:(lia)) as [Hcap|[k [Hk Hrest]]]; lia
  end.
Qed.

Lemma proof_of_prepare_dungeon_entail_wit_6_1_split_goal_4 : prepare_dungeon_entail_wit_6_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(rewrite Zlength_replace_Znth; lia).
Qed.

Lemma proof_of_prepare_dungeon_entail_wit_6_1_split_goal_5 : prepare_dungeon_entail_wit_6_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(rewrite Zlength_replace_Znth; lia).
Qed.

Lemma proof_of_prepare_dungeon_entail_wit_6_1 : prepare_dungeon_entail_wit_6_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_prepare_dungeon_entail_wit_6_1_split_goal_1.
  - Goal_apply proof_of_prepare_dungeon_entail_wit_6_1_split_goal_2.
  - Goal_apply proof_of_prepare_dungeon_entail_wit_6_1_split_goal_3.
  - Goal_apply proof_of_prepare_dungeon_entail_wit_6_1_split_goal_4.
  - Goal_apply proof_of_prepare_dungeon_entail_wit_6_1_split_goal_5.
Qed.

Lemma proof_of_prepare_dungeon_entail_wit_6_2_split_goal_1 : prepare_dungeon_entail_wit_6_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  replace (top + 1 - 1) with top by lia.
  rewrite Znth_replace_Znth_Same by lia. lia.
Qed.

Lemma proof_of_prepare_dungeon_entail_wit_6_2_split_goal_2 : prepare_dungeon_entail_wit_6_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  eapply push__right_skyline; [eassumption|lia|lia|].
  first [left; assumption | right; lia].
Qed.

Lemma proof_of_prepare_dungeon_entail_wit_6_2_split_goal_3 : prepare_dungeon_entail_wit_6_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  match goal with H : RightSkyline _ _ _ _ _ _ |- _ =>
    pose proof H as [Hb _]; pose proof (Hb (top-1) ltac:(lia)) as Hlast
  end.
  eapply greater_update__right_skyline; [eassumption|lia|lia|lia|].
  eapply nearest__right_skyline; [eassumption|lia].
Qed.

Lemma proof_of_prepare_dungeon_entail_wit_6_2_split_goal_4 : prepare_dungeon_entail_wit_6_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(rewrite Zlength_replace_Znth; lia).
Qed.

Lemma proof_of_prepare_dungeon_entail_wit_6_2_split_goal_5 : prepare_dungeon_entail_wit_6_2_split_goal_5.
Proof.
  LLM_pre_process ltac:(rewrite Zlength_replace_Znth; lia).
Qed.

Lemma proof_of_prepare_dungeon_entail_wit_6_2 : prepare_dungeon_entail_wit_6_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_prepare_dungeon_entail_wit_6_2_split_goal_1.
  - Goal_apply proof_of_prepare_dungeon_entail_wit_6_2_split_goal_2.
  - Goal_apply proof_of_prepare_dungeon_entail_wit_6_2_split_goal_3.
  - Goal_apply proof_of_prepare_dungeon_entail_wit_6_2_split_goal_4.
  - Goal_apply proof_of_prepare_dungeon_entail_wit_6_2_split_goal_5.
Qed.

Lemma proof_of_prepare_dungeon_entail_wit_7_split_goal_1 : prepare_dungeon_entail_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold LeftSkyline. repeat split; intros; lia.
Qed.

Lemma proof_of_prepare_dungeon_entail_wit_7_split_goal_2 : prepare_dungeon_entail_wit_7_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold LeftGreater. repeat split; auto; intros; lia.
Qed.

Lemma proof_of_prepare_dungeon_entail_wit_7_split_goal_3 : prepare_dungeon_entail_wit_7_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (i = 0) by lia. subst i. exact PreH25.
Qed.

Lemma proof_of_prepare_dungeon_entail_wit_7 : prepare_dungeon_entail_wit_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_prepare_dungeon_entail_wit_7_split_goal_1.
  - Goal_apply proof_of_prepare_dungeon_entail_wit_7_split_goal_2.
  - Goal_apply proof_of_prepare_dungeon_entail_wit_7_split_goal_3.
Qed.

Lemma proof_of_prepare_dungeon_entail_wit_8_split_goal_1 : prepare_dungeon_entail_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply skyline_cap__left_skyline; [exact PreH27|].
  unfold DungeonSums in PreH8. destruct PreH8 as [_ [_ [_ [_ [_ [_ [_ Hvals]]]]]]].
  specialize (Hvals i ltac:(lia)). lia.
Qed.

Lemma proof_of_prepare_dungeon_entail_wit_8 : prepare_dungeon_entail_wit_8.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_prepare_dungeon_entail_wit_8_split_goal_1.
Qed.

Lemma proof_of_prepare_dungeon_entail_wit_9_split_goal_1 : prepare_dungeon_entail_wit_9_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold LeftSkyline in PreH28. destruct PreH28 as [A _].
  specialize (A ((top-1)-1) ltac:(lia)). lia.
Qed.

Lemma proof_of_prepare_dungeon_entail_wit_9_split_goal_2 : prepare_dungeon_entail_wit_9_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply skyline_pop__left_skyline; [lia|exact PreH28|exact PreH1].
Qed.

Lemma proof_of_prepare_dungeon_entail_wit_9 : prepare_dungeon_entail_wit_9.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_prepare_dungeon_entail_wit_9_split_goal_1.
  - Goal_apply proof_of_prepare_dungeon_entail_wit_9_split_goal_2.
Qed.

Lemma proof_of_prepare_dungeon_entail_wit_10_1_split_goal_1 : prepare_dungeon_entail_wit_10_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (0+1-1) with 0 by lia.
  rewrite Znth_replace_Znth_Same by lia. lia.
Qed.

Lemma proof_of_prepare_dungeon_entail_wit_10_1_split_goal_2 : prepare_dungeon_entail_wit_10_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply skyline_push__left_skyline; [lia|lia| |lia].
  subst top. exact PreH28.
Qed.

Lemma proof_of_prepare_dungeon_entail_wit_10_1_split_goal_3 : prepare_dungeon_entail_wit_10_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply left_link_extend__left_skyline with (t:=top) (st:=st); eauto; try lia.
  all: left; auto.
Qed.

Lemma proof_of_prepare_dungeon_entail_wit_10_1_split_goal_4 : prepare_dungeon_entail_wit_10_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth. assumption.
Qed.

Lemma proof_of_prepare_dungeon_entail_wit_10_1_split_goal_5 : prepare_dungeon_entail_wit_10_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth. assumption.
Qed.

Lemma proof_of_prepare_dungeon_entail_wit_10_1 : prepare_dungeon_entail_wit_10_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_prepare_dungeon_entail_wit_10_1_split_goal_1.
  - Goal_apply proof_of_prepare_dungeon_entail_wit_10_1_split_goal_2.
  - Goal_apply proof_of_prepare_dungeon_entail_wit_10_1_split_goal_3.
  - Goal_apply proof_of_prepare_dungeon_entail_wit_10_1_split_goal_4.
  - Goal_apply proof_of_prepare_dungeon_entail_wit_10_1_split_goal_5.
Qed.

Lemma proof_of_prepare_dungeon_entail_wit_10_2_split_goal_1 : prepare_dungeon_entail_wit_10_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (top+1-1) with top by lia.
  rewrite Znth_replace_Znth_Same by lia. lia.
Qed.

Lemma proof_of_prepare_dungeon_entail_wit_10_2_split_goal_2 : prepare_dungeon_entail_wit_10_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply skyline_push__left_skyline; [lia|lia|exact PreH29|]. intros _. lia.
Qed.

Lemma proof_of_prepare_dungeon_entail_wit_10_2_split_goal_3 : prepare_dungeon_entail_wit_10_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply left_link_extend__left_skyline with (t:=top) (st:=st); eauto; try lia.
  all: right; repeat split; auto; lia.
Qed.

Lemma proof_of_prepare_dungeon_entail_wit_10_2_split_goal_4 : prepare_dungeon_entail_wit_10_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth. assumption.
Qed.

Lemma proof_of_prepare_dungeon_entail_wit_10_2_split_goal_5 : prepare_dungeon_entail_wit_10_2_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth. assumption.
Qed.

Lemma proof_of_prepare_dungeon_entail_wit_10_2 : prepare_dungeon_entail_wit_10_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_prepare_dungeon_entail_wit_10_2_split_goal_1.
  - Goal_apply proof_of_prepare_dungeon_entail_wit_10_2_split_goal_2.
  - Goal_apply proof_of_prepare_dungeon_entail_wit_10_2_split_goal_3.
  - Goal_apply proof_of_prepare_dungeon_entail_wit_10_2_split_goal_4.
  - Goal_apply proof_of_prepare_dungeon_entail_wit_10_2_split_goal_5.
Qed.

Lemma proof_of_prepare_dungeon_return_wit_1_split_goal_1 : prepare_dungeon_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (i-1=n) as E by lia.
  unfold DungeonTables. rewrite E in PreH26. split; [exact PreH8|].
  split; [exact PreH25|]. split; assumption.
Qed.

Lemma proof_of_prepare_dungeon_return_wit_1 : prepare_dungeon_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_prepare_dungeon_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_coordinate_rank_entail_wit_1_split_goal_1 : coordinate_rank_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: first [assumption | (intros; lia) | (intros; eauto)].

Qed.

Lemma proof_of_coordinate_rank_entail_wit_1_split_goal_2 : coordinate_rank_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: first [assumption | (intros; lia) | (intros; eauto)].

Qed.

Lemma proof_of_coordinate_rank_entail_wit_1 : coordinate_rank_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_coordinate_rank_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_coordinate_rank_entail_wit_1_split_goal_2.
Qed.

Lemma proof_of_coordinate_rank_entail_wit_2_split_goal_1 : coordinate_rank_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Z.quot_div_nonneg by lia.
  all: pose proof (Z.mod_pos_bound (low+high+1) 2 ltac:(lia)).
  all: pose proof (Z.div_mod (low+high+1) 2 ltac:(lia)).
  all: nia.
Qed.

Lemma proof_of_coordinate_rank_entail_wit_2_split_goal_2 : coordinate_rank_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Z.quot_div_nonneg by lia.
  all: pose proof (Z.mod_pos_bound (low+high+1) 2 ltac:(lia)).
  all: pose proof (Z.div_mod (low+high+1) 2 ltac:(lia)).
  all: nia.
Qed.

Lemma proof_of_coordinate_rank_entail_wit_2 : coordinate_rank_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_coordinate_rank_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_coordinate_rank_entail_wit_2_split_goal_2.
Qed.

Lemma proof_of_coordinate_rank_entail_wit_3_1_split_goal_1 : coordinate_rank_entail_wit_3_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z.eq_dec k middle) as [Heq|Hne].
  - subst k. lia.
  - pose proof (coordinate_strict_order__coordinate_rank x n k middle ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH13).
    lia.
Qed.

Lemma proof_of_coordinate_rank_entail_wit_3_1 : coordinate_rank_entail_wit_3_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_coordinate_rank_entail_wit_3_1_split_goal_1.
Qed.

Lemma proof_of_coordinate_rank_entail_wit_3_2_split_goal_1 : coordinate_rank_entail_wit_3_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z.eq_dec middle k) as [Heq|Hne].
  - subst k. lia.
  - pose proof (coordinate_strict_order__coordinate_rank x n middle k ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH13).
    lia.
Qed.

Lemma proof_of_coordinate_rank_entail_wit_3_2 : coordinate_rank_entail_wit_3_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_coordinate_rank_entail_wit_3_2_split_goal_1.
Qed.

Lemma proof_of_coordinate_rank_return_wit_1_split_goal_1 : coordinate_rank_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: apply PreH13; lia.
Qed.

Lemma proof_of_coordinate_rank_return_wit_1 : coordinate_rank_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_coordinate_rank_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_first_right_wall_entail_wit_1_split_goal_1 : first_right_wall_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || assumption).
Qed.

Lemma proof_of_first_right_wall_entail_wit_1 : first_right_wall_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_first_right_wall_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_first_right_wall_entail_wit_2_split_goal_1 : first_right_wall_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || assumption).
  destruct (Z_lt_dec k start_2).
  - apply PreH13. lia.
  - destruct (Z.eq_dec k start_2) as [->|Hneq]; [exact PreH1|].
    destruct PreH10 as [_ [_ Hlinks]].
    specialize (Hlinks start_2 ltac:(lia)).
    destruct Hlinks as [_ [_ Hbetween]].
    specialize (Hbetween k ltac:(lia)). lia.
Qed.

Lemma proof_of_first_right_wall_entail_wit_2_split_goal_2 : first_right_wall_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || assumption).
  match goal with H : RightGreater _ _ _ _ _ |- _ =>
    destruct H as [_ [_ Hlinks]]; specialize (Hlinks start_2 ltac:(lia)); lia
  end.
Qed.

Lemma proof_of_first_right_wall_entail_wit_2_split_goal_3 : first_right_wall_entail_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || assumption).
  match goal with H : RightGreater _ _ _ _ _ |- _ =>
    destruct H as [_ [_ Hlinks]]; specialize (Hlinks start_2 ltac:(lia)); lia
  end.
Qed.

Lemma proof_of_first_right_wall_entail_wit_2 : first_right_wall_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_first_right_wall_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_first_right_wall_entail_wit_2_split_goal_2.
  - Goal_apply proof_of_first_right_wall_entail_wit_2_split_goal_3.
Qed.

Lemma proof_of_first_left_wall_entail_wit_1_split_goal_1 : first_left_wall_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || assumption).
Qed.

Lemma proof_of_first_left_wall_entail_wit_1 : first_left_wall_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_first_left_wall_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_first_left_wall_entail_wit_2_split_goal_1 : first_left_wall_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || assumption).
  destruct (Z_lt_dec start_2 k).
  - apply PreH13. lia.
  - destruct (Z.eq_dec k start_2) as [->|Hneq]; [exact PreH1|].
    destruct PreH10 as [_ [_ Hlinks]].
    specialize (Hlinks start_2 ltac:(lia)).
    destruct Hlinks as [_ [_ Hbetween]].
    specialize (Hbetween k ltac:(lia)). lia.
Qed.

Lemma proof_of_first_left_wall_entail_wit_2_split_goal_2 : first_left_wall_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || assumption).
  match goal with H : LeftGreater _ _ _ _ _ |- _ =>
    destruct H as [_ [_ Hlinks]]; specialize (Hlinks start_2 ltac:(lia)); lia
  end.
Qed.

Lemma proof_of_first_left_wall_entail_wit_2_split_goal_3 : first_left_wall_entail_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || assumption).
  match goal with H : LeftGreater _ _ _ _ _ |- _ =>
    destruct H as [_ [_ Hlinks]]; specialize (Hlinks start_2 ltac:(lia)); lia
  end.
Qed.

Lemma proof_of_first_left_wall_entail_wit_2 : first_left_wall_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_first_left_wall_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_first_left_wall_entail_wit_2_split_goal_2.
  - Goal_apply proof_of_first_left_wall_entail_wit_2_split_goal_3.
Qed.

Lemma proof_of_finish_challenge_safety_wit_17_split_goal_1 : finish_challenge_safety_wit_17_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: pose proof (PreH35 (right + 1) ltac:(lia)) as Hcoordinate.
  all: destruct Hcoordinate as [Hcoordinate_lo Hcoordinate_hi].
  all: try dump_pre_spatial.
  all: lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_17_split_goal_2 : finish_challenge_safety_wit_17_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: pose proof (PreH35 (right + 1) ltac:(lia)) as Hcoordinate.
  all: destruct Hcoordinate as [Hcoordinate_lo Hcoordinate_hi].
  all: try dump_pre_spatial.
  all: lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_17 : finish_challenge_safety_wit_17.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_safety_wit_17_split_goal_1.
  - Goal_apply proof_of_finish_challenge_safety_wit_17_split_goal_2.
Qed.

Lemma proof_of_finish_challenge_safety_wit_18_split_goal_1 : finish_challenge_safety_wit_18_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: pose proof (PreH35 (right + 1) ltac:(lia)) as Hcoordinate.
  all: destruct Hcoordinate as [Hcoordinate_lo Hcoordinate_hi].
  all: try dump_pre_spatial.
  all: lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_18_split_goal_2 : finish_challenge_safety_wit_18_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: pose proof (PreH35 (right + 1) ltac:(lia)) as Hcoordinate.
  all: destruct Hcoordinate as [Hcoordinate_lo Hcoordinate_hi].
  all: try dump_pre_spatial.
  all: lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_18 : finish_challenge_safety_wit_18.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_safety_wit_18_split_goal_1.
  - Goal_apply proof_of_finish_challenge_safety_wit_18_split_goal_2.
Qed.

Lemma proof_of_finish_challenge_safety_wit_24_split_goal_1 : finish_challenge_safety_wit_24_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: pose proof (PreH35 (left - 1) ltac:(lia)) as Hcoordinate.
  all: destruct Hcoordinate as [Hcoordinate_lo Hcoordinate_hi].
  all: try dump_pre_spatial.
  all: lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_24_split_goal_2 : finish_challenge_safety_wit_24_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: pose proof (PreH35 (left - 1) ltac:(lia)) as Hcoordinate.
  all: destruct Hcoordinate as [Hcoordinate_lo Hcoordinate_hi].
  all: try dump_pre_spatial.
  all: lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_24 : finish_challenge_safety_wit_24.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_safety_wit_24_split_goal_1.
  - Goal_apply proof_of_finish_challenge_safety_wit_24_split_goal_2.
Qed.

Lemma proof_of_finish_challenge_safety_wit_35_split_goal_1 : finish_challenge_safety_wit_35_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try dump_pre_spatial.
  pose proof (prefix_bound__safety_right_early a p rq lq nr nl n maximum_attack right ltac:(assumption) ltac:(lia) ltac:(lia)) as HR.
  pose proof (prefix_bound__safety_right_early a p rq lq nr nl n maximum_attack retval ltac:(assumption) ltac:(lia) ltac:(lia)) as HE.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_35_split_goal_2 : finish_challenge_safety_wit_35_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try dump_pre_spatial.
  pose proof (prefix_bound__safety_right_early a p rq lq nr nl n maximum_attack right ltac:(assumption) ltac:(lia) ltac:(lia)) as HR.
  pose proof (prefix_bound__safety_right_early a p rq lq nr nl n maximum_attack retval ltac:(assumption) ltac:(lia) ltac:(lia)) as HE.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_35 : finish_challenge_safety_wit_35.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_safety_wit_35_split_goal_1.
  - Goal_apply proof_of_finish_challenge_safety_wit_35_split_goal_2.
Qed.

Lemma proof_of_finish_challenge_safety_wit_36_split_goal_1 : finish_challenge_safety_wit_36_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try dump_pre_spatial.
  pose proof (prefix_bound__safety_right_early a p rq lq nr nl n maximum_attack right ltac:(assumption) ltac:(lia) ltac:(lia)) as HR.
  pose proof (prefix_bound__safety_right_early a p rq lq nr nl n maximum_attack retval ltac:(assumption) ltac:(lia) ltac:(lia)) as HE.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_36_split_goal_2 : finish_challenge_safety_wit_36_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try dump_pre_spatial.
  pose proof (prefix_bound__safety_right_early a p rq lq nr nl n maximum_attack right ltac:(assumption) ltac:(lia) ltac:(lia)) as HR.
  pose proof (prefix_bound__safety_right_early a p rq lq nr nl n maximum_attack retval ltac:(assumption) ltac:(lia) ltac:(lia)) as HE.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_36 : finish_challenge_safety_wit_36.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_safety_wit_36_split_goal_1.
  - Goal_apply proof_of_finish_challenge_safety_wit_36_split_goal_2.
Qed.

Lemma proof_of_finish_challenge_safety_wit_39_split_goal_1 : finish_challenge_safety_wit_39_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try dump_pre_spatial.
  pose proof (prefix_bound__safety_right_early a p rq lq nr nl n maximum_attack retval ltac:(assumption) ltac:(lia) ltac:(lia)) as HE.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_39_split_goal_2 : finish_challenge_safety_wit_39_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try dump_pre_spatial.
  pose proof (prefix_bound__safety_right_early a p rq lq nr nl n maximum_attack retval ltac:(assumption) ltac:(lia) ltac:(lia)) as HE.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_39 : finish_challenge_safety_wit_39.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_safety_wit_39_split_goal_1.
  - Goal_apply proof_of_finish_challenge_safety_wit_39_split_goal_2.
Qed.

Lemma proof_of_finish_challenge_safety_wit_40_split_goal_1 : finish_challenge_safety_wit_40_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try dump_pre_spatial.
  pose proof (prefix_bound__safety_right_early a p rq lq nr nl n maximum_attack retval ltac:(assumption) ltac:(lia) ltac:(lia)) as HE.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_40_split_goal_2 : finish_challenge_safety_wit_40_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try dump_pre_spatial.
  pose proof (prefix_bound__safety_right_early a p rq lq nr nl n maximum_attack retval ltac:(assumption) ltac:(lia) ltac:(lia)) as HE.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_40 : finish_challenge_safety_wit_40.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_safety_wit_40_split_goal_1.
  - Goal_apply proof_of_finish_challenge_safety_wit_40_split_goal_2.
Qed.

Lemma proof_of_finish_challenge_safety_wit_41_split_goal_1 : finish_challenge_safety_wit_41_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try dump_pre_spatial.
  pose proof (prefix_bound__safety_right_early a p rq lq nr nl n maximum_attack right ltac:(assumption) ltac:(lia) ltac:(lia)) as HR.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_41_split_goal_2 : finish_challenge_safety_wit_41_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try dump_pre_spatial.
  pose proof (prefix_bound__safety_right_early a p rq lq nr nl n maximum_attack right ltac:(assumption) ltac:(lia) ltac:(lia)) as HR.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_41 : finish_challenge_safety_wit_41.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_safety_wit_41_split_goal_1.
  - Goal_apply proof_of_finish_challenge_safety_wit_41_split_goal_2.
Qed.

Lemma proof_of_finish_challenge_safety_wit_42_split_goal_1 : finish_challenge_safety_wit_42_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try dump_pre_spatial.
  pose proof (prefix_bound__safety_right_early a p rq lq nr nl n maximum_attack right ltac:(assumption) ltac:(lia) ltac:(lia)) as HR.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_42_split_goal_2 : finish_challenge_safety_wit_42_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try dump_pre_spatial.
  pose proof (prefix_bound__safety_right_early a p rq lq nr nl n maximum_attack right ltac:(assumption) ltac:(lia) ltac:(lia)) as HR.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_42 : finish_challenge_safety_wit_42.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_safety_wit_42_split_goal_1.
  - Goal_apply proof_of_finish_challenge_safety_wit_42_split_goal_2.
Qed.

Lemma proof_of_finish_challenge_safety_wit_48_split_goal_1 : finish_challenge_safety_wit_48_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH47 as [HSums _].
  unfold DungeonSums in HSums.
  destruct HSums as [_ [_ [_ [_ [_ [_ [HPrefix _]]]]]]].
  pose proof (proj2 (HPrefix (left - 1) ltac:(lia))) as HLeftPrefix.
  pose proof (proj2 (HPrefix ((retval + 1) - 1) ltac:(lia))) as HResultPrefix.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_48_split_goal_2 : finish_challenge_safety_wit_48_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH47 as [HSums _].
  unfold DungeonSums in HSums.
  destruct HSums as [_ [_ [_ [_ [_ [_ [HPrefix _]]]]]]].
  pose proof (proj2 (HPrefix (left - 1) ltac:(lia))) as HLeftPrefix.
  pose proof (proj2 (HPrefix ((retval + 1) - 1) ltac:(lia))) as HResultPrefix.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_48 : finish_challenge_safety_wit_48.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_safety_wit_48_split_goal_1.
  - Goal_apply proof_of_finish_challenge_safety_wit_48_split_goal_2.
Qed.

Lemma proof_of_finish_challenge_safety_wit_52_split_goal_1 : finish_challenge_safety_wit_52_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH47 as [HSums _].
  unfold DungeonSums in HSums.
  destruct HSums as [_ [_ [_ [_ [_ [_ [HPrefix _]]]]]]].
  pose proof (proj2 (HPrefix (left - 1) ltac:(lia))) as HLeftPrefix.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_52_split_goal_2 : finish_challenge_safety_wit_52_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH47 as [HSums _].
  unfold DungeonSums in HSums.
  destruct HSums as [_ [_ [_ [_ [_ [_ [HPrefix _]]]]]]].
  pose proof (proj2 (HPrefix (left - 1) ltac:(lia))) as HLeftPrefix.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_52 : finish_challenge_safety_wit_52.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_safety_wit_52_split_goal_1.
  - Goal_apply proof_of_finish_challenge_safety_wit_52_split_goal_2.
Qed.

Lemma proof_of_finish_challenge_safety_wit_53_split_goal_1 : finish_challenge_safety_wit_53_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH47 as [HSums _].
  unfold DungeonSums in HSums.
  destruct HSums as [_ [_ [_ [_ [_ [_ [HPrefix _]]]]]]].
  pose proof (proj2 (HPrefix (left - 1) ltac:(lia))) as HLeftPrefix.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_53_split_goal_2 : finish_challenge_safety_wit_53_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH47 as [HSums _].
  unfold DungeonSums in HSums.
  destruct HSums as [_ [_ [_ [_ [_ [_ [HPrefix _]]]]]]].
  pose proof (proj2 (HPrefix (left - 1) ltac:(lia))) as HLeftPrefix.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_53 : finish_challenge_safety_wit_53.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_safety_wit_53_split_goal_1.
  - Goal_apply proof_of_finish_challenge_safety_wit_53_split_goal_2.
Qed.

Lemma proof_of_finish_challenge_safety_wit_66_split_goal_1 : finish_challenge_safety_wit_66_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try dump_pre_spatial.
  pose proof (prefix_bound__safety_right_early a p rq lq nr nl n maximum_attack right ltac:(assumption) ltac:(lia) ltac:(lia)) as HR.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_66_split_goal_2 : finish_challenge_safety_wit_66_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try dump_pre_spatial.
  pose proof (prefix_bound__safety_right_early a p rq lq nr nl n maximum_attack right ltac:(assumption) ltac:(lia) ltac:(lia)) as HR.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_66 : finish_challenge_safety_wit_66.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_safety_wit_66_split_goal_1.
  - Goal_apply proof_of_finish_challenge_safety_wit_66_split_goal_2.
Qed.

Lemma proof_of_finish_challenge_safety_wit_69_split_goal_1 : finish_challenge_safety_wit_69_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try dump_pre_spatial.
  pose proof (prefix_bound__safety_right_early a p rq lq nr nl n maximum_attack right ltac:(assumption) ltac:(lia) ltac:(lia)) as HR.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_69_split_goal_2 : finish_challenge_safety_wit_69_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try dump_pre_spatial.
  pose proof (prefix_bound__safety_right_early a p rq lq nr nl n maximum_attack right ltac:(assumption) ltac:(lia) ltac:(lia)) as HR.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_69 : finish_challenge_safety_wit_69.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_safety_wit_69_split_goal_1.
  - Goal_apply proof_of_finish_challenge_safety_wit_69_split_goal_2.
Qed.

Lemma proof_of_finish_challenge_safety_wit_72_split_goal_1 : finish_challenge_safety_wit_72_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: pose proof (PreH46 retval ltac:(lia)) as Hcoordinate.
  all: destruct Hcoordinate as [Hcoordinate_lo Hcoordinate_hi].
  all: try dump_pre_spatial.
  all: lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_72_split_goal_2 : finish_challenge_safety_wit_72_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: pose proof (PreH46 retval ltac:(lia)) as Hcoordinate.
  all: destruct Hcoordinate as [Hcoordinate_lo Hcoordinate_hi].
  all: try dump_pre_spatial.
  all: lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_72 : finish_challenge_safety_wit_72.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_safety_wit_72_split_goal_1.
  - Goal_apply proof_of_finish_challenge_safety_wit_72_split_goal_2.
Qed.

Lemma proof_of_finish_challenge_safety_wit_73_split_goal_1 : finish_challenge_safety_wit_73_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: pose proof (PreH46 retval ltac:(lia)) as Hcoordinate.
  all: destruct Hcoordinate as [Hcoordinate_lo Hcoordinate_hi].
  all: try dump_pre_spatial.
  all: lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_73_split_goal_2 : finish_challenge_safety_wit_73_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: pose proof (PreH46 retval ltac:(lia)) as Hcoordinate.
  all: destruct Hcoordinate as [Hcoordinate_lo Hcoordinate_hi].
  all: try dump_pre_spatial.
  all: lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_73 : finish_challenge_safety_wit_73.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_safety_wit_73_split_goal_1.
  - Goal_apply proof_of_finish_challenge_safety_wit_73_split_goal_2.
Qed.

Lemma proof_of_finish_challenge_safety_wit_78_split_goal_1 : finish_challenge_safety_wit_78_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try dump_pre_spatial.
  pose proof (prefix_bound__safety_right_early a p rq lq nr nl n maximum_attack right ltac:(assumption) ltac:(lia) ltac:(lia)) as HR.
  pose proof (prefix_bound__safety_right_early a p rq lq nr nl n maximum_attack retval_2 ltac:(assumption) ltac:(lia) ltac:(lia)) as HE.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_78_split_goal_2 : finish_challenge_safety_wit_78_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try dump_pre_spatial.
  pose proof (prefix_bound__safety_right_early a p rq lq nr nl n maximum_attack right ltac:(assumption) ltac:(lia) ltac:(lia)) as HR.
  pose proof (prefix_bound__safety_right_early a p rq lq nr nl n maximum_attack retval_2 ltac:(assumption) ltac:(lia) ltac:(lia)) as HE.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_78 : finish_challenge_safety_wit_78.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_safety_wit_78_split_goal_1.
  - Goal_apply proof_of_finish_challenge_safety_wit_78_split_goal_2.
Qed.

Lemma proof_of_finish_challenge_safety_wit_79_split_goal_1 : finish_challenge_safety_wit_79_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try dump_pre_spatial.
  pose proof (prefix_bound__safety_right_early a p rq lq nr nl n maximum_attack right ltac:(assumption) ltac:(lia) ltac:(lia)) as HR.
  pose proof (prefix_bound__safety_right_early a p rq lq nr nl n maximum_attack retval_2 ltac:(assumption) ltac:(lia) ltac:(lia)) as HE.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_79_split_goal_2 : finish_challenge_safety_wit_79_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try dump_pre_spatial.
  pose proof (prefix_bound__safety_right_early a p rq lq nr nl n maximum_attack right ltac:(assumption) ltac:(lia) ltac:(lia)) as HR.
  pose proof (prefix_bound__safety_right_early a p rq lq nr nl n maximum_attack retval_2 ltac:(assumption) ltac:(lia) ltac:(lia)) as HE.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_79 : finish_challenge_safety_wit_79.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_safety_wit_79_split_goal_1.
  - Goal_apply proof_of_finish_challenge_safety_wit_79_split_goal_2.
Qed.

Lemma proof_of_finish_challenge_safety_wit_80_split_goal_1 : finish_challenge_safety_wit_80_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try dump_pre_spatial.
  pose proof (prefix_bound__safety_right_early a p rq lq nr nl n maximum_attack right ltac:(assumption) ltac:(lia) ltac:(lia)) as HR.
  pose proof (prefix_bound__safety_right_early a p rq lq nr nl n maximum_attack retval_2 ltac:(assumption) ltac:(lia) ltac:(lia)) as HE.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_80_split_goal_2 : finish_challenge_safety_wit_80_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try dump_pre_spatial.
  pose proof (prefix_bound__safety_right_early a p rq lq nr nl n maximum_attack right ltac:(assumption) ltac:(lia) ltac:(lia)) as HR.
  pose proof (prefix_bound__safety_right_early a p rq lq nr nl n maximum_attack retval_2 ltac:(assumption) ltac:(lia) ltac:(lia)) as HE.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_80 : finish_challenge_safety_wit_80.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_safety_wit_80_split_goal_1.
  - Goal_apply proof_of_finish_challenge_safety_wit_80_split_goal_2.
Qed.

Lemma proof_of_finish_challenge_safety_wit_81_split_goal_1 : finish_challenge_safety_wit_81_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try dump_pre_spatial.
  pose proof (prefix_bound__safety_right_early a p rq lq nr nl n maximum_attack right ltac:(assumption) ltac:(lia) ltac:(lia)) as HR.
  pose proof (prefix_bound__safety_right_early a p rq lq nr nl n maximum_attack retval_2 ltac:(assumption) ltac:(lia) ltac:(lia)) as HE.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_81_split_goal_2 : finish_challenge_safety_wit_81_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try dump_pre_spatial.
  pose proof (prefix_bound__safety_right_early a p rq lq nr nl n maximum_attack right ltac:(assumption) ltac:(lia) ltac:(lia)) as HR.
  pose proof (prefix_bound__safety_right_early a p rq lq nr nl n maximum_attack retval_2 ltac:(assumption) ltac:(lia) ltac:(lia)) as HE.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_81 : finish_challenge_safety_wit_81.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_safety_wit_81_split_goal_1.
  - Goal_apply proof_of_finish_challenge_safety_wit_81_split_goal_2.
Qed.

Lemma proof_of_finish_challenge_safety_wit_86_split_goal_1 : finish_challenge_safety_wit_86_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (dungeon_prefix_bound__safety_right_late a p rq lq nr nl n maximum_attack retval_2 ltac:(assumption) ltac:(lia)) as Hprefix0.
  try dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_86_split_goal_2 : finish_challenge_safety_wit_86_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (dungeon_prefix_bound__safety_right_late a p rq lq nr nl n maximum_attack retval_2 ltac:(assumption) ltac:(lia)) as Hprefix0.
  try dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_86 : finish_challenge_safety_wit_86.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_safety_wit_86_split_goal_1.
  - Goal_apply proof_of_finish_challenge_safety_wit_86_split_goal_2.
Qed.

Lemma proof_of_finish_challenge_safety_wit_87_split_goal_1 : finish_challenge_safety_wit_87_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (dungeon_prefix_bound__safety_right_late a p rq lq nr nl n maximum_attack retval_2 ltac:(assumption) ltac:(lia)) as Hprefix0.
  try dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_87_split_goal_2 : finish_challenge_safety_wit_87_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (dungeon_prefix_bound__safety_right_late a p rq lq nr nl n maximum_attack retval_2 ltac:(assumption) ltac:(lia)) as Hprefix0.
  try dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_87 : finish_challenge_safety_wit_87.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_safety_wit_87_split_goal_1.
  - Goal_apply proof_of_finish_challenge_safety_wit_87_split_goal_2.
Qed.

Lemma proof_of_finish_challenge_safety_wit_88_split_goal_1 : finish_challenge_safety_wit_88_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (dungeon_prefix_bound__safety_right_late a p rq lq nr nl n maximum_attack retval_2 ltac:(assumption) ltac:(lia)) as Hprefix0.
  try dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_88_split_goal_2 : finish_challenge_safety_wit_88_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (dungeon_prefix_bound__safety_right_late a p rq lq nr nl n maximum_attack retval_2 ltac:(assumption) ltac:(lia)) as Hprefix0.
  try dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_88 : finish_challenge_safety_wit_88.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_safety_wit_88_split_goal_1.
  - Goal_apply proof_of_finish_challenge_safety_wit_88_split_goal_2.
Qed.

Lemma proof_of_finish_challenge_safety_wit_89_split_goal_1 : finish_challenge_safety_wit_89_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (dungeon_prefix_bound__safety_right_late a p rq lq nr nl n maximum_attack retval_2 ltac:(assumption) ltac:(lia)) as Hprefix0.
  try dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_89_split_goal_2 : finish_challenge_safety_wit_89_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (dungeon_prefix_bound__safety_right_late a p rq lq nr nl n maximum_attack retval_2 ltac:(assumption) ltac:(lia)) as Hprefix0.
  try dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_89 : finish_challenge_safety_wit_89.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_safety_wit_89_split_goal_1.
  - Goal_apply proof_of_finish_challenge_safety_wit_89_split_goal_2.
Qed.

Lemma proof_of_finish_challenge_safety_wit_90_split_goal_1 : finish_challenge_safety_wit_90_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (dungeon_prefix_bound__safety_right_late a p rq lq nr nl n maximum_attack right ltac:(assumption) ltac:(lia)) as Hprefix0.
  try dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_90_split_goal_2 : finish_challenge_safety_wit_90_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (dungeon_prefix_bound__safety_right_late a p rq lq nr nl n maximum_attack right ltac:(assumption) ltac:(lia)) as Hprefix0.
  try dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_90 : finish_challenge_safety_wit_90.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_safety_wit_90_split_goal_1.
  - Goal_apply proof_of_finish_challenge_safety_wit_90_split_goal_2.
Qed.

Lemma proof_of_finish_challenge_safety_wit_91_split_goal_1 : finish_challenge_safety_wit_91_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (dungeon_prefix_bound__safety_right_late a p rq lq nr nl n maximum_attack right ltac:(assumption) ltac:(lia)) as Hprefix0.
  try dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_91_split_goal_2 : finish_challenge_safety_wit_91_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (dungeon_prefix_bound__safety_right_late a p rq lq nr nl n maximum_attack right ltac:(assumption) ltac:(lia)) as Hprefix0.
  try dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_91 : finish_challenge_safety_wit_91.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_safety_wit_91_split_goal_1.
  - Goal_apply proof_of_finish_challenge_safety_wit_91_split_goal_2.
Qed.

Lemma proof_of_finish_challenge_safety_wit_92_split_goal_1 : finish_challenge_safety_wit_92_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (dungeon_prefix_bound__safety_right_late a p rq lq nr nl n maximum_attack right ltac:(assumption) ltac:(lia)) as Hprefix0.
  try dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_92_split_goal_2 : finish_challenge_safety_wit_92_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (dungeon_prefix_bound__safety_right_late a p rq lq nr nl n maximum_attack right ltac:(assumption) ltac:(lia)) as Hprefix0.
  try dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_92 : finish_challenge_safety_wit_92.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_safety_wit_92_split_goal_1.
  - Goal_apply proof_of_finish_challenge_safety_wit_92_split_goal_2.
Qed.

Lemma proof_of_finish_challenge_safety_wit_93_split_goal_1 : finish_challenge_safety_wit_93_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (dungeon_prefix_bound__safety_right_late a p rq lq nr nl n maximum_attack right ltac:(assumption) ltac:(lia)) as Hprefix0.
  try dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_93_split_goal_2 : finish_challenge_safety_wit_93_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (dungeon_prefix_bound__safety_right_late a p rq lq nr nl n maximum_attack right ltac:(assumption) ltac:(lia)) as Hprefix0.
  try dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_93 : finish_challenge_safety_wit_93.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_safety_wit_93_split_goal_1.
  - Goal_apply proof_of_finish_challenge_safety_wit_93_split_goal_2.
Qed.

Lemma proof_of_finish_challenge_safety_wit_100_split_goal_1 : finish_challenge_safety_wit_100_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (dungeon_prefix_bound__safety_right_late a p rq lq nr nl n maximum_attack (retval - 1) ltac:(assumption) ltac:(lia)) as Hprefix0.
  pose proof (dungeon_prefix_bound__safety_right_late a p rq lq nr nl n maximum_attack right ltac:(assumption) ltac:(lia)) as Hprefix1.
  try dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_100_split_goal_2 : finish_challenge_safety_wit_100_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (dungeon_prefix_bound__safety_right_late a p rq lq nr nl n maximum_attack (retval - 1) ltac:(assumption) ltac:(lia)) as Hprefix0.
  pose proof (dungeon_prefix_bound__safety_right_late a p rq lq nr nl n maximum_attack right ltac:(assumption) ltac:(lia)) as Hprefix1.
  try dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_100 : finish_challenge_safety_wit_100.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_safety_wit_100_split_goal_1.
  - Goal_apply proof_of_finish_challenge_safety_wit_100_split_goal_2.
Qed.

Lemma proof_of_finish_challenge_safety_wit_101_split_goal_1 : finish_challenge_safety_wit_101_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (dungeon_prefix_bound__safety_right_late a p rq lq nr nl n maximum_attack (retval - 1) ltac:(assumption) ltac:(lia)) as Hprefix0.
  try dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_101_split_goal_2 : finish_challenge_safety_wit_101_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (dungeon_prefix_bound__safety_right_late a p rq lq nr nl n maximum_attack (retval - 1) ltac:(assumption) ltac:(lia)) as Hprefix0.
  try dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_101 : finish_challenge_safety_wit_101.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_safety_wit_101_split_goal_1.
  - Goal_apply proof_of_finish_challenge_safety_wit_101_split_goal_2.
Qed.

Lemma proof_of_finish_challenge_safety_wit_104_split_goal_1 : finish_challenge_safety_wit_104_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (dungeon_prefix_bound__safety_right_late a p rq lq nr nl n maximum_attack (retval - 1) ltac:(assumption) ltac:(lia)) as Hprefix0.
  pose proof (dungeon_prefix_bound__safety_right_late a p rq lq nr nl n maximum_attack right ltac:(assumption) ltac:(lia)) as Hprefix1.
  try dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_104_split_goal_2 : finish_challenge_safety_wit_104_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (dungeon_prefix_bound__safety_right_late a p rq lq nr nl n maximum_attack (retval - 1) ltac:(assumption) ltac:(lia)) as Hprefix0.
  pose proof (dungeon_prefix_bound__safety_right_late a p rq lq nr nl n maximum_attack right ltac:(assumption) ltac:(lia)) as Hprefix1.
  try dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_104 : finish_challenge_safety_wit_104.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_safety_wit_104_split_goal_1.
  - Goal_apply proof_of_finish_challenge_safety_wit_104_split_goal_2.
Qed.

Lemma proof_of_finish_challenge_safety_wit_105_split_goal_1 : finish_challenge_safety_wit_105_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (dungeon_prefix_bound__safety_right_late a p rq lq nr nl n maximum_attack (retval - 1) ltac:(assumption) ltac:(lia)) as Hprefix0.
  try dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_105_split_goal_2 : finish_challenge_safety_wit_105_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (dungeon_prefix_bound__safety_right_late a p rq lq nr nl n maximum_attack (retval - 1) ltac:(assumption) ltac:(lia)) as Hprefix0.
  try dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_105 : finish_challenge_safety_wit_105.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_safety_wit_105_split_goal_1.
  - Goal_apply proof_of_finish_challenge_safety_wit_105_split_goal_2.
Qed.

Lemma proof_of_finish_challenge_safety_wit_112_split_goal_1 : finish_challenge_safety_wit_112_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: pose proof (PreH47 retval ltac:(lia)) as Hcoordinate.
  all: destruct Hcoordinate as [Hcoordinate_lo Hcoordinate_hi].
  all: try dump_pre_spatial.
  all: lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_112_split_goal_2 : finish_challenge_safety_wit_112_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: pose proof (PreH47 retval ltac:(lia)) as Hcoordinate.
  all: destruct Hcoordinate as [Hcoordinate_lo Hcoordinate_hi].
  all: try dump_pre_spatial.
  all: lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_112 : finish_challenge_safety_wit_112.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_safety_wit_112_split_goal_1.
  - Goal_apply proof_of_finish_challenge_safety_wit_112_split_goal_2.
Qed.

Lemma proof_of_finish_challenge_safety_wit_113_split_goal_1 : finish_challenge_safety_wit_113_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: pose proof (PreH47 retval ltac:(lia)) as Hcoordinate.
  all: destruct Hcoordinate as [Hcoordinate_lo Hcoordinate_hi].
  all: try dump_pre_spatial.
  all: lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_113_split_goal_2 : finish_challenge_safety_wit_113_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: pose proof (PreH47 retval ltac:(lia)) as Hcoordinate.
  all: destruct Hcoordinate as [Hcoordinate_lo Hcoordinate_hi].
  all: try dump_pre_spatial.
  all: lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_113 : finish_challenge_safety_wit_113.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_safety_wit_113_split_goal_1.
  - Goal_apply proof_of_finish_challenge_safety_wit_113_split_goal_2.
Qed.

Lemma proof_of_finish_challenge_safety_wit_114_split_goal_1 : finish_challenge_safety_wit_114_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: pose proof (PreH47 retval ltac:(lia)) as Hcoordinate.
  all: destruct Hcoordinate as [Hcoordinate_lo Hcoordinate_hi].
  all: try dump_pre_spatial.
  all: lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_114_split_goal_2 : finish_challenge_safety_wit_114_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: pose proof (PreH47 retval ltac:(lia)) as Hcoordinate.
  all: destruct Hcoordinate as [Hcoordinate_lo Hcoordinate_hi].
  all: try dump_pre_spatial.
  all: lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_114 : finish_challenge_safety_wit_114.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_safety_wit_114_split_goal_1.
  - Goal_apply proof_of_finish_challenge_safety_wit_114_split_goal_2.
Qed.

Lemma proof_of_finish_challenge_safety_wit_115_split_goal_1 : finish_challenge_safety_wit_115_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: pose proof (PreH47 retval ltac:(lia)) as Hcoordinate.
  all: destruct Hcoordinate as [Hcoordinate_lo Hcoordinate_hi].
  all: try dump_pre_spatial.
  all: lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_115_split_goal_2 : finish_challenge_safety_wit_115_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: pose proof (PreH47 retval ltac:(lia)) as Hcoordinate.
  all: destruct Hcoordinate as [Hcoordinate_lo Hcoordinate_hi].
  all: try dump_pre_spatial.
  all: lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_115 : finish_challenge_safety_wit_115.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_safety_wit_115_split_goal_1.
  - Goal_apply proof_of_finish_challenge_safety_wit_115_split_goal_2.
Qed.

Lemma proof_of_finish_challenge_safety_wit_121_split_goal_1 : finish_challenge_safety_wit_121_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH41 as [HSums _].
  unfold DungeonSums in HSums.
  destruct HSums as [_ [_ [_ [_ [_ [_ [HPrefix _]]]]]]].
  pose proof (proj2 (HPrefix (left - 1) ltac:(lia))) as HLeftPrefix.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_121_split_goal_2 : finish_challenge_safety_wit_121_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH41 as [HSums _].
  unfold DungeonSums in HSums.
  destruct HSums as [_ [_ [_ [_ [_ [_ [HPrefix _]]]]]]].
  pose proof (proj2 (HPrefix (left - 1) ltac:(lia))) as HLeftPrefix.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_121 : finish_challenge_safety_wit_121.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_safety_wit_121_split_goal_1.
  - Goal_apply proof_of_finish_challenge_safety_wit_121_split_goal_2.
Qed.

Lemma proof_of_finish_challenge_safety_wit_127_split_goal_1 : finish_challenge_safety_wit_127_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: pose proof (PreH46 retval ltac:(lia)) as Hcoordinate.
  all: destruct Hcoordinate as [Hcoordinate_lo Hcoordinate_hi].
  all: try dump_pre_spatial.
  all: lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_127_split_goal_2 : finish_challenge_safety_wit_127_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: pose proof (PreH46 retval ltac:(lia)) as Hcoordinate.
  all: destruct Hcoordinate as [Hcoordinate_lo Hcoordinate_hi].
  all: try dump_pre_spatial.
  all: lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_127 : finish_challenge_safety_wit_127.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_safety_wit_127_split_goal_1.
  - Goal_apply proof_of_finish_challenge_safety_wit_127_split_goal_2.
Qed.

Lemma proof_of_finish_challenge_safety_wit_138_split_goal_1 : finish_challenge_safety_wit_138_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH56 as [HSums _].
  unfold DungeonSums in HSums.
  destruct HSums as [_ [_ [_ [_ [_ [_ [HPrefix _]]]]]]].
  pose proof (proj2 (HPrefix (left - 1) ltac:(lia))) as HLeftPrefix.
  pose proof (proj2 (HPrefix ((retval_2 + 1) - 1) ltac:(lia))) as HResultPrefix.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_138_split_goal_2 : finish_challenge_safety_wit_138_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH56 as [HSums _].
  unfold DungeonSums in HSums.
  destruct HSums as [_ [_ [_ [_ [_ [_ [HPrefix _]]]]]]].
  pose proof (proj2 (HPrefix (left - 1) ltac:(lia))) as HLeftPrefix.
  pose proof (proj2 (HPrefix ((retval_2 + 1) - 1) ltac:(lia))) as HResultPrefix.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_138 : finish_challenge_safety_wit_138.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_safety_wit_138_split_goal_1.
  - Goal_apply proof_of_finish_challenge_safety_wit_138_split_goal_2.
Qed.

Lemma proof_of_finish_challenge_safety_wit_139_split_goal_1 : finish_challenge_safety_wit_139_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH55 as [HSums _].
  unfold DungeonSums in HSums.
  destruct HSums as [_ [_ [_ [_ [_ [_ [HPrefix _]]]]]]].
  pose proof (proj2 (HPrefix (left - 1) ltac:(lia))) as HLeftPrefix.
  pose proof (proj2 (HPrefix ((retval_2 + 1) - 1) ltac:(lia))) as HResultPrefix.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_139_split_goal_2 : finish_challenge_safety_wit_139_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH55 as [HSums _].
  unfold DungeonSums in HSums.
  destruct HSums as [_ [_ [_ [_ [_ [_ [HPrefix _]]]]]]].
  pose proof (proj2 (HPrefix (left - 1) ltac:(lia))) as HLeftPrefix.
  pose proof (proj2 (HPrefix ((retval_2 + 1) - 1) ltac:(lia))) as HResultPrefix.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_139 : finish_challenge_safety_wit_139.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_safety_wit_139_split_goal_1.
  - Goal_apply proof_of_finish_challenge_safety_wit_139_split_goal_2.
Qed.

Lemma proof_of_finish_challenge_safety_wit_146_split_goal_1 : finish_challenge_safety_wit_146_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH56 as [HSums _].
  unfold DungeonSums in HSums.
  destruct HSums as [_ [_ [_ [_ [_ [_ [HPrefix _]]]]]]].
  pose proof (proj2 (HPrefix (left - 1) ltac:(lia))) as HLeftPrefix.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_146_split_goal_2 : finish_challenge_safety_wit_146_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH56 as [HSums _].
  unfold DungeonSums in HSums.
  destruct HSums as [_ [_ [_ [_ [_ [_ [HPrefix _]]]]]]].
  pose proof (proj2 (HPrefix (left - 1) ltac:(lia))) as HLeftPrefix.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_146 : finish_challenge_safety_wit_146.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_safety_wit_146_split_goal_1.
  - Goal_apply proof_of_finish_challenge_safety_wit_146_split_goal_2.
Qed.

Lemma proof_of_finish_challenge_safety_wit_147_split_goal_1 : finish_challenge_safety_wit_147_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH55 as [HSums _].
  unfold DungeonSums in HSums.
  destruct HSums as [_ [_ [_ [_ [_ [_ [HPrefix _]]]]]]].
  pose proof (proj2 (HPrefix (left - 1) ltac:(lia))) as HLeftPrefix.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_147_split_goal_2 : finish_challenge_safety_wit_147_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH55 as [HSums _].
  unfold DungeonSums in HSums.
  destruct HSums as [_ [_ [_ [_ [_ [_ [HPrefix _]]]]]]].
  pose proof (proj2 (HPrefix (left - 1) ltac:(lia))) as HLeftPrefix.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_147 : finish_challenge_safety_wit_147.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_safety_wit_147_split_goal_1.
  - Goal_apply proof_of_finish_challenge_safety_wit_147_split_goal_2.
Qed.

Lemma proof_of_finish_challenge_safety_wit_148_split_goal_1 : finish_challenge_safety_wit_148_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH56 as [HSums _].
  unfold DungeonSums in HSums.
  destruct HSums as [_ [_ [_ [_ [_ [_ [HPrefix _]]]]]]].
  pose proof (proj2 (HPrefix (left - 1) ltac:(lia))) as HLeftPrefix.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_148_split_goal_2 : finish_challenge_safety_wit_148_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH56 as [HSums _].
  unfold DungeonSums in HSums.
  destruct HSums as [_ [_ [_ [_ [_ [_ [HPrefix _]]]]]]].
  pose proof (proj2 (HPrefix (left - 1) ltac:(lia))) as HLeftPrefix.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_148 : finish_challenge_safety_wit_148.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_safety_wit_148_split_goal_1.
  - Goal_apply proof_of_finish_challenge_safety_wit_148_split_goal_2.
Qed.

Lemma proof_of_finish_challenge_safety_wit_149_split_goal_1 : finish_challenge_safety_wit_149_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH55 as [HSums _].
  unfold DungeonSums in HSums.
  destruct HSums as [_ [_ [_ [_ [_ [_ [HPrefix _]]]]]]].
  pose proof (proj2 (HPrefix (left - 1) ltac:(lia))) as HLeftPrefix.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_149_split_goal_2 : finish_challenge_safety_wit_149_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH55 as [HSums _].
  unfold DungeonSums in HSums.
  destruct HSums as [_ [_ [_ [_ [_ [_ [HPrefix _]]]]]]].
  pose proof (proj2 (HPrefix (left - 1) ltac:(lia))) as HLeftPrefix.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_149 : finish_challenge_safety_wit_149.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_safety_wit_149_split_goal_1.
  - Goal_apply proof_of_finish_challenge_safety_wit_149_split_goal_2.
Qed.

Lemma proof_of_finish_challenge_safety_wit_165_split_goal_1 : finish_challenge_safety_wit_165_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH50 as [HSums _].
  unfold DungeonSums in HSums.
  destruct HSums as [_ [_ [_ [_ [_ [_ [HPrefix _]]]]]]].
  pose proof (proj2 (HPrefix (left - 1) ltac:(lia))) as HLeftPrefix.
  pose proof (proj2 (HPrefix retval ltac:(lia))) as HResultPrefix.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_165_split_goal_2 : finish_challenge_safety_wit_165_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH50 as [HSums _].
  unfold DungeonSums in HSums.
  destruct HSums as [_ [_ [_ [_ [_ [_ [HPrefix _]]]]]]].
  pose proof (proj2 (HPrefix (left - 1) ltac:(lia))) as HLeftPrefix.
  pose proof (proj2 (HPrefix retval ltac:(lia))) as HResultPrefix.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_165 : finish_challenge_safety_wit_165.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_safety_wit_165_split_goal_1.
  - Goal_apply proof_of_finish_challenge_safety_wit_165_split_goal_2.
Qed.

Lemma proof_of_finish_challenge_safety_wit_166_split_goal_1 : finish_challenge_safety_wit_166_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH50 as [HSums _].
  unfold DungeonSums in HSums.
  destruct HSums as [_ [_ [_ [_ [_ [_ [HPrefix _]]]]]]].
  pose proof (proj2 (HPrefix (left - 1) ltac:(lia))) as HLeftPrefix.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_166_split_goal_2 : finish_challenge_safety_wit_166_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH50 as [HSums _].
  unfold DungeonSums in HSums.
  destruct HSums as [_ [_ [_ [_ [_ [_ [HPrefix _]]]]]]].
  pose proof (proj2 (HPrefix (left - 1) ltac:(lia))) as HLeftPrefix.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_166 : finish_challenge_safety_wit_166.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_safety_wit_166_split_goal_1.
  - Goal_apply proof_of_finish_challenge_safety_wit_166_split_goal_2.
Qed.

Lemma proof_of_finish_challenge_safety_wit_171_split_goal_1 : finish_challenge_safety_wit_171_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: pose proof (PreH47 retval ltac:(lia)) as Hcoordinate.
  all: destruct Hcoordinate as [Hcoordinate_lo Hcoordinate_hi].
  all: try dump_pre_spatial.
  all: lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_171_split_goal_2 : finish_challenge_safety_wit_171_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: pose proof (PreH47 retval ltac:(lia)) as Hcoordinate.
  all: destruct Hcoordinate as [Hcoordinate_lo Hcoordinate_hi].
  all: try dump_pre_spatial.
  all: lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_171 : finish_challenge_safety_wit_171.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_safety_wit_171_split_goal_1.
  - Goal_apply proof_of_finish_challenge_safety_wit_171_split_goal_2.
Qed.

Lemma proof_of_finish_challenge_safety_wit_172_split_goal_1 : finish_challenge_safety_wit_172_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: pose proof (PreH47 retval ltac:(lia)) as Hcoordinate.
  all: destruct Hcoordinate as [Hcoordinate_lo Hcoordinate_hi].
  all: try dump_pre_spatial.
  all: lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_172_split_goal_2 : finish_challenge_safety_wit_172_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: pose proof (PreH47 retval ltac:(lia)) as Hcoordinate.
  all: destruct Hcoordinate as [Hcoordinate_lo Hcoordinate_hi].
  all: try dump_pre_spatial.
  all: lia.
Qed.

Lemma proof_of_finish_challenge_safety_wit_172 : finish_challenge_safety_wit_172.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_safety_wit_172_split_goal_1.
  - Goal_apply proof_of_finish_challenge_safety_wit_172_split_goal_2.
Qed.

Lemma proof_of_finish_challenge_entail_wit_1_split_goal_1 : finish_challenge_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold ClearedInterval.
  exists {| hero_time := 0; hero_position := origin; hero_power := power;
            hero_direction := 1; hero_alive := fun k => 1 <= k <= n |}.
  split; [apply Relation_Operators.rt_refl |].
  change (0 = remaining - remaining /\ origin = origin /\
    power = power /\ 1 = 1 /\
    (forall k : Z, (1 <= k <= n <->
      1 <= k <= n /\ (k < retval + 1 \/ retval < k)))).
  split; [lia |].
  split; [reflexivity |].
  split; [reflexivity |].
  split; [reflexivity |].
  intros k; split.
  - intros Hk; split; [exact Hk | lia].
  - intros [Hk _]; exact Hk.
Qed.

Lemma proof_of_finish_challenge_entail_wit_1_split_goal_2 : finish_challenge_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: apply PreH4; lia.
Qed.

Lemma proof_of_finish_challenge_entail_wit_1_split_goal_3 : finish_challenge_entail_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: assert (Hb : origin < Znth (retval + 1) x 0) by (apply PreH4; lia).
  all: lia.
Qed.

Lemma proof_of_finish_challenge_entail_wit_1_split_goal_4 : finish_challenge_entail_wit_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: replace (retval + 1 - 1) with retval by lia.
  all: apply PreH3; lia.
Qed.

Lemma proof_of_finish_challenge_entail_wit_1_split_goal_5 : finish_challenge_entail_wit_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_finish_challenge_entail_wit_1_split_goal_6 : finish_challenge_entail_wit_1_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Zsublist_nil by lia; cbn; lia.
Qed.

Lemma proof_of_finish_challenge_entail_wit_1 : finish_challenge_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_finish_challenge_entail_wit_1_split_goal_2.
  - Goal_apply proof_of_finish_challenge_entail_wit_1_split_goal_3.
  - Goal_apply proof_of_finish_challenge_entail_wit_1_split_goal_4.
  - Goal_apply proof_of_finish_challenge_entail_wit_1_split_goal_5.
  - Goal_apply proof_of_finish_challenge_entail_wit_1_split_goal_6.
Qed.

Lemma proof_of_finish_challenge_entail_wit_4_1_split_goal_1 : finish_challenge_entail_wit_4_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply cleared_right__physical_transitions with (p:=p) (rq:=rq) (lq:=lq) (direction:=direction); eauto; try lia.
  all: try (exact (proj1 PreH51)).
  all: try (intros; eauto; lia).
Qed.

Lemma proof_of_finish_challenge_entail_wit_4_1_split_goal_2 : finish_challenge_entail_wit_4_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intros.
  pose proof (coord_strict__physical_transitions n x (left-1) retval PreH53 PreH49 ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma proof_of_finish_challenge_entail_wit_4_1_split_goal_3 : finish_challenge_entail_wit_4_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (retval-1+1) with retval by lia.
  replace (retval+1-1) with retval by lia. lia.
Qed.

Lemma proof_of_finish_challenge_entail_wit_4_1_split_goal_4 : finish_challenge_entail_wit_4_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intros.
  pose proof (coord_strict__physical_transitions n x (left-1) retval PreH53 PreH49 ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma proof_of_finish_challenge_entail_wit_4_1_split_goal_5 : finish_challenge_entail_wit_4_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intros. pose proof (proj1 PreH51) as HS.
  destruct HS as [Ha [Hp [Hr [Hl [Hat [H0 [Hprefix Hreq]]]]]]].
  destruct (Hreq retval ltac:(lia)) as [Hq _].
  specialize (PreH6 ltac:(lia)).
  replace (retval-1+1) with retval by lia. repeat split; lia.
Qed.

Lemma proof_of_finish_challenge_entail_wit_4_1_split_goal_6 : finish_challenge_entail_wit_4_1_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH48 retval ltac:(lia)). lia.
Qed.

Lemma proof_of_finish_challenge_entail_wit_4_1_split_goal_7 : finish_challenge_entail_wit_4_1_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH48 retval ltac:(lia)). lia.
Qed.

Lemma proof_of_finish_challenge_entail_wit_4_1_split_goal_8 : finish_challenge_entail_wit_4_1_split_goal_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (power_right__physical_transitions n a p rq lq power power_2 left right retval (proj1 PreH51) ltac:(lia) ltac:(lia) PreH36) as Hpower.
  replace (retval-1+1) with retval by lia. exact Hpower.
Qed.

Lemma proof_of_finish_challenge_entail_wit_4_1_split_goal_9 : finish_challenge_entail_wit_4_1_split_goal_9.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (power_right__physical_transitions n a p rq lq power power_2 left right retval (proj1 PreH51) ltac:(lia) ltac:(lia) PreH36) as Hpower.
  pose proof (power_bounds__physical_transitions n a p rq lq power left retval (proj1 PreH51) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma proof_of_finish_challenge_entail_wit_4_1_split_goal_10 : finish_challenge_entail_wit_4_1_split_goal_10.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (power_right__physical_transitions n a p rq lq power power_2 left right retval (proj1 PreH51) ltac:(lia) ltac:(lia) PreH36) as Hpower.
  pose proof (power_bounds__physical_transitions n a p rq lq power left retval (proj1 PreH51) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma proof_of_finish_challenge_entail_wit_4_1_split_goal_11 : finish_challenge_entail_wit_4_1_split_goal_11.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z.eq_dec (right+1) retval) as [Heq|Hneq].
  - rewrite Heq in *. specialize (PreH46 ltac:(lia)). lia.
  - pose proof (coord_strict__physical_transitions n x (right+1) retval PreH53 PreH49 ltac:(lia) ltac:(lia)).
    specialize (PreH46 ltac:(lia)). lia.
Qed.

Lemma proof_of_finish_challenge_entail_wit_4_1 : finish_challenge_entail_wit_4_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_entail_wit_4_1_split_goal_1.
  - Goal_apply proof_of_finish_challenge_entail_wit_4_1_split_goal_2.
  - Goal_apply proof_of_finish_challenge_entail_wit_4_1_split_goal_3.
  - Goal_apply proof_of_finish_challenge_entail_wit_4_1_split_goal_4.
  - Goal_apply proof_of_finish_challenge_entail_wit_4_1_split_goal_5.
  - Goal_apply proof_of_finish_challenge_entail_wit_4_1_split_goal_6.
  - Goal_apply proof_of_finish_challenge_entail_wit_4_1_split_goal_7.
  - Goal_apply proof_of_finish_challenge_entail_wit_4_1_split_goal_8.
  - Goal_apply proof_of_finish_challenge_entail_wit_4_1_split_goal_9.
  - Goal_apply proof_of_finish_challenge_entail_wit_4_1_split_goal_10.
  - Goal_apply proof_of_finish_challenge_entail_wit_4_1_split_goal_11.
Qed.

Lemma proof_of_finish_challenge_entail_wit_4_2_split_goal_1 : finish_challenge_entail_wit_4_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply cleared_right__physical_transitions with (p:=p) (rq:=rq) (lq:=lq) (direction:=direction); eauto; try lia.
  all: try (exact (proj1 PreH52)).
  all: try (intros; eauto; lia).
Qed.

Lemma proof_of_finish_challenge_entail_wit_4_2_split_goal_2 : finish_challenge_entail_wit_4_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intros.
  pose proof (coord_strict__physical_transitions n x (left-1) retval PreH54 PreH50 ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma proof_of_finish_challenge_entail_wit_4_2_split_goal_3 : finish_challenge_entail_wit_4_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (retval-1+1) with retval by lia.
  replace (retval+1-1) with retval by lia. lia.
Qed.

Lemma proof_of_finish_challenge_entail_wit_4_2_split_goal_4 : finish_challenge_entail_wit_4_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intros.
  pose proof (coord_strict__physical_transitions n x (left-1) retval PreH54 PreH50 ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma proof_of_finish_challenge_entail_wit_4_2_split_goal_5 : finish_challenge_entail_wit_4_2_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intros. pose proof (proj1 PreH52) as HS.
  destruct HS as [Ha [Hp [Hr [Hl [Hat [H0 [Hprefix Hreq]]]]]]].
  destruct (Hreq retval ltac:(lia)) as [Hq _].
  specialize (PreH7 ltac:(lia)).
  replace (retval-1+1) with retval by lia. repeat split; lia.
Qed.

Lemma proof_of_finish_challenge_entail_wit_4_2_split_goal_6 : finish_challenge_entail_wit_4_2_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH49 retval ltac:(lia)). lia.
Qed.

Lemma proof_of_finish_challenge_entail_wit_4_2_split_goal_7 : finish_challenge_entail_wit_4_2_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH49 retval ltac:(lia)). lia.
Qed.

Lemma proof_of_finish_challenge_entail_wit_4_2_split_goal_8 : finish_challenge_entail_wit_4_2_split_goal_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (power_right__physical_transitions n a p rq lq power power_2 left right retval (proj1 PreH52) ltac:(lia) ltac:(lia) PreH37) as Hpower.
  replace (retval-1+1) with retval by lia. exact Hpower.
Qed.

Lemma proof_of_finish_challenge_entail_wit_4_2_split_goal_9 : finish_challenge_entail_wit_4_2_split_goal_9.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (power_right__physical_transitions n a p rq lq power power_2 left right retval (proj1 PreH52) ltac:(lia) ltac:(lia) PreH37) as Hpower.
  pose proof (power_bounds__physical_transitions n a p rq lq power left retval (proj1 PreH52) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma proof_of_finish_challenge_entail_wit_4_2_split_goal_10 : finish_challenge_entail_wit_4_2_split_goal_10.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (power_right__physical_transitions n a p rq lq power power_2 left right retval (proj1 PreH52) ltac:(lia) ltac:(lia) PreH37) as Hpower.
  pose proof (power_bounds__physical_transitions n a p rq lq power left retval (proj1 PreH52) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma proof_of_finish_challenge_entail_wit_4_2_split_goal_11 : finish_challenge_entail_wit_4_2_split_goal_11.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z.eq_dec (right+1) retval) as [Heq|Hneq].
  - rewrite Heq in *. specialize (PreH47 ltac:(lia)). lia.
  - pose proof (coord_strict__physical_transitions n x (right+1) retval PreH54 PreH50 ltac:(lia) ltac:(lia)).
    specialize (PreH47 ltac:(lia)). lia.
Qed.

Lemma proof_of_finish_challenge_entail_wit_4_2 : finish_challenge_entail_wit_4_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_entail_wit_4_2_split_goal_1.
  - Goal_apply proof_of_finish_challenge_entail_wit_4_2_split_goal_2.
  - Goal_apply proof_of_finish_challenge_entail_wit_4_2_split_goal_3.
  - Goal_apply proof_of_finish_challenge_entail_wit_4_2_split_goal_4.
  - Goal_apply proof_of_finish_challenge_entail_wit_4_2_split_goal_5.
  - Goal_apply proof_of_finish_challenge_entail_wit_4_2_split_goal_6.
  - Goal_apply proof_of_finish_challenge_entail_wit_4_2_split_goal_7.
  - Goal_apply proof_of_finish_challenge_entail_wit_4_2_split_goal_8.
  - Goal_apply proof_of_finish_challenge_entail_wit_4_2_split_goal_9.
  - Goal_apply proof_of_finish_challenge_entail_wit_4_2_split_goal_10.
  - Goal_apply proof_of_finish_challenge_entail_wit_4_2_split_goal_11.
Qed.

Lemma proof_of_finish_challenge_entail_wit_4_3_split_goal_1 : finish_challenge_entail_wit_4_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply cleared_left__physical_transitions with (p:=p) (rq:=rq) (lq:=lq) (direction:=direction); eauto; try lia.
  all: try (exact (proj1 PreH52)).
  all: try (intros; eauto; lia).
Qed.

Lemma proof_of_finish_challenge_entail_wit_4_3_split_goal_2 : finish_challenge_entail_wit_4_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intros.
  pose proof (coord_strict__physical_transitions n x retval (right+1) PreH54 PreH50 ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma proof_of_finish_challenge_entail_wit_4_3_split_goal_3 : finish_challenge_entail_wit_4_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intros.
  pose proof (coord_strict__physical_transitions n x retval (right+1) PreH54 PreH50 ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma proof_of_finish_challenge_entail_wit_4_3_split_goal_4 : finish_challenge_entail_wit_4_3_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (retval-1+1) with retval by lia.
  replace (retval+1-1) with retval by lia. lia.
Qed.

Lemma proof_of_finish_challenge_entail_wit_4_3_split_goal_5 : finish_challenge_entail_wit_4_3_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intros. pose proof (proj1 PreH52) as HS.
  destruct HS as [Ha [Hp [Hr [Hl [Hat [H0 [Hprefix Hreq]]]]]]].
  destruct (Hreq retval ltac:(lia)) as [_ [Hq _]].
  specialize (PreH7 ltac:(lia)).
  replace (retval+1-1) with retval by lia. repeat split; lia.
Qed.

Lemma proof_of_finish_challenge_entail_wit_4_3_split_goal_6 : finish_challenge_entail_wit_4_3_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH49 retval ltac:(lia)). lia.
Qed.

Lemma proof_of_finish_challenge_entail_wit_4_3_split_goal_7 : finish_challenge_entail_wit_4_3_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH49 retval ltac:(lia)). lia.
Qed.

Lemma proof_of_finish_challenge_entail_wit_4_3_split_goal_8 : finish_challenge_entail_wit_4_3_split_goal_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (power_left__physical_transitions n a p rq lq power power_2 left right retval (proj1 PreH52) ltac:(lia) ltac:(lia) ltac:(lia) PreH37) as Hpower.
  replace (retval-1+1) with retval by lia. exact Hpower.
Qed.

Lemma proof_of_finish_challenge_entail_wit_4_3_split_goal_9 : finish_challenge_entail_wit_4_3_split_goal_9.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (power_left__physical_transitions n a p rq lq power power_2 left right retval (proj1 PreH52) ltac:(lia) ltac:(lia) ltac:(lia) PreH37) as Hpower.
  pose proof (power_bounds__physical_transitions n a p rq lq power (retval+1) (right+1) (proj1 PreH52) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma proof_of_finish_challenge_entail_wit_4_3_split_goal_10 : finish_challenge_entail_wit_4_3_split_goal_10.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (power_left__physical_transitions n a p rq lq power power_2 left right retval (proj1 PreH52) ltac:(lia) ltac:(lia) ltac:(lia) PreH37) as Hpower.
  pose proof (power_bounds__physical_transitions n a p rq lq power (retval+1) (right+1) (proj1 PreH52) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma proof_of_finish_challenge_entail_wit_4_3_split_goal_11 : finish_challenge_entail_wit_4_3_split_goal_11.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z.eq_dec retval (left-1)) as [Heq|Hneq].
  - rewrite Heq in *. specialize (PreH48 ltac:(lia)). lia.
  - pose proof (coord_strict__physical_transitions n x retval (left-1) PreH54 PreH50 ltac:(lia) ltac:(lia)).
    specialize (PreH48 ltac:(lia)). lia.
Qed.

Lemma proof_of_finish_challenge_entail_wit_4_3 : finish_challenge_entail_wit_4_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_entail_wit_4_3_split_goal_1.
  - Goal_apply proof_of_finish_challenge_entail_wit_4_3_split_goal_2.
  - Goal_apply proof_of_finish_challenge_entail_wit_4_3_split_goal_3.
  - Goal_apply proof_of_finish_challenge_entail_wit_4_3_split_goal_4.
  - Goal_apply proof_of_finish_challenge_entail_wit_4_3_split_goal_5.
  - Goal_apply proof_of_finish_challenge_entail_wit_4_3_split_goal_6.
  - Goal_apply proof_of_finish_challenge_entail_wit_4_3_split_goal_7.
  - Goal_apply proof_of_finish_challenge_entail_wit_4_3_split_goal_8.
  - Goal_apply proof_of_finish_challenge_entail_wit_4_3_split_goal_9.
  - Goal_apply proof_of_finish_challenge_entail_wit_4_3_split_goal_10.
  - Goal_apply proof_of_finish_challenge_entail_wit_4_3_split_goal_11.
Qed.

Lemma proof_of_finish_challenge_return_wit_1_split_goal_1 : finish_challenge_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply interval_terminal__terminal_guards; [eassumption|eassumption|eassumption| | | | | | ]; try lia; intuition lia.
Qed.

Lemma proof_of_finish_challenge_return_wit_1 : finish_challenge_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_finish_challenge_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_finish_challenge_return_wit_2_split_goal_1 : finish_challenge_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply interval_terminal__terminal_guards; [eassumption|eassumption|eassumption| | | | | | ]; try lia; intuition lia.
Qed.

Lemma proof_of_finish_challenge_return_wit_2 : finish_challenge_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_finish_challenge_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_finish_challenge_return_wit_3_split_goal_1 : finish_challenge_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply interval_terminal__terminal_guards; [eassumption|eassumption|eassumption| | | | | | ]; try lia; intuition lia.
Qed.

Lemma proof_of_finish_challenge_return_wit_3 : finish_challenge_return_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_finish_challenge_return_wit_3_split_goal_1.
Qed.

Lemma proof_of_finish_challenge_return_wit_4_split_goal_1 : finish_challenge_return_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (E : retval=left-1) by lia. rewrite E. lia.
Qed.

Lemma proof_of_finish_challenge_return_wit_4_split_goal_2 : finish_challenge_return_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (E : retval=left-1) by lia. rewrite E. lia.
Qed.

Lemma proof_of_finish_challenge_return_wit_4_split_goal_3 : finish_challenge_return_wit_4_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (E : retval=left-1) by lia. rewrite E in *.
  replace (power_2 + Znth (left-1) p 0 - Znth (left-1) p 0) with power_2 by lia.
  destruct (PreH44 (conj PreH41 PreH40)) as [[Hrn Hpos] Hrightloss].
  destruct PreH52 as [Hs Htables].
  destruct Hs as [Hla [Hlp [Hlr [Hll [Hatt [Hp0 [Hpsum Hq]]]]]]].
  destruct (Hq (left-1) ltac:(lia)) as [Hrq [Hlq Hbounds]].
  specialize (PreH7 ltac:(lia)). rewrite Hlq in PreH7.
  eapply (trapped_interval_result__permanent_traps n a x power origin remaining left right position power_2 direction remaining_2).
  - exact PreH54.
  - exact PreH50.
  - lia.
  - lia.
  - lia.
  - lia.
  - exact Hrightloss.
  - right. split; assumption.
  - exact PreH60.
Qed.

Lemma proof_of_finish_challenge_return_wit_4 : finish_challenge_return_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_return_wit_4_split_goal_1.
  - Goal_apply proof_of_finish_challenge_return_wit_4_split_goal_2.
  - Goal_apply proof_of_finish_challenge_return_wit_4_split_goal_3.
Qed.

Lemma proof_of_finish_challenge_return_wit_5_split_goal_1 : finish_challenge_return_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: specialize (PreH4 (left-1) ltac:(lia)); lia.
Qed.

Lemma proof_of_finish_challenge_return_wit_5 : finish_challenge_return_wit_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_finish_challenge_return_wit_5_split_goal_1.
Qed.

Lemma proof_of_finish_challenge_return_wit_6_split_goal_1 : finish_challenge_return_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: specialize (PreH4 (left-1) ltac:(lia)); lia.
Qed.

Lemma proof_of_finish_challenge_return_wit_6 : finish_challenge_return_wit_6.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_finish_challenge_return_wit_6_split_goal_1.
Qed.

Lemma proof_of_finish_challenge_return_wit_7_split_goal_1 : finish_challenge_return_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with HT : DungeonTables _ _ _ _ _ _ _ _ |- _ =>
    pose proof (proj1 HT) as Hs end.
  pose proof (final_power_bounds__left_final n a p rq lq power power_2 left right (retval_2+1)
    Hs ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(assumption)) as Hbounds.
  lia.
Qed.

Lemma proof_of_finish_challenge_return_wit_7_split_goal_2 : finish_challenge_return_wit_7_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with HT : DungeonTables _ _ _ _ _ _ _ _ |- _ =>
    pose proof (proj1 HT) as Hs end.
  pose proof (final_power_bounds__left_final n a p rq lq power power_2 left right (retval_2+1)
    Hs ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(assumption)) as Hbounds.
  lia.
Qed.

Lemma proof_of_finish_challenge_return_wit_7_split_goal_3 : finish_challenge_return_wit_7_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst direction.
  eapply (left_rank_finish__left_final n a x p rq lq nr nl maximum_attack power origin remaining left right position power_2 remaining_2 retval_2).
  - exact PreH55.
  - exact PreH6.
  - exact PreH53.
  - lia.
  - lia.
  - lia.
  - lia.
  - lia.
  - exact PreH4.
  - exact PreH5.
  - intros Hleft. apply PreH51. lia.
  - exact PreH49.
  - right. intros k Hk. apply PreH11. lia.
  - exact PreH63.
Qed.

Lemma proof_of_finish_challenge_return_wit_7 : finish_challenge_return_wit_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_return_wit_7_split_goal_1.
  - Goal_apply proof_of_finish_challenge_return_wit_7_split_goal_2.
  - Goal_apply proof_of_finish_challenge_return_wit_7_split_goal_3.
Qed.

Lemma proof_of_finish_challenge_return_wit_8_split_goal_1 : finish_challenge_return_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with HT : DungeonTables _ _ _ _ _ _ _ _ |- _ =>
    pose proof (proj1 HT) as Hs end.
  pose proof (final_power_bounds__left_final n a p rq lq power power_2 left right (retval_2+1)
    Hs ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(assumption)) as Hbounds.
  lia.
Qed.

Lemma proof_of_finish_challenge_return_wit_8_split_goal_2 : finish_challenge_return_wit_8_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with HT : DungeonTables _ _ _ _ _ _ _ _ |- _ =>
    pose proof (proj1 HT) as Hs end.
  pose proof (final_power_bounds__left_final n a p rq lq power power_2 left right (retval_2+1)
    Hs ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(assumption)) as Hbounds.
  lia.
Qed.

Lemma proof_of_finish_challenge_return_wit_8_split_goal_3 : finish_challenge_return_wit_8_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hwall : retval<=retval_2).
  { destruct (Z_le_gt_dec retval retval_2); [assumption|].
    specialize (PreH5 retval ltac:(lia)). lia. }
  subst direction.
  eapply (left_rank_finish__left_final n a x p rq lq nr nl maximum_attack power origin remaining left right position power_2 remaining_2 retval_2).
  - exact PreH56.
  - exact PreH6.
  - exact PreH54.
  - lia.
  - lia.
  - lia.
  - lia.
  - lia.
  - exact PreH4.
  - exact PreH5.
  - intros Hleft. apply PreH52. lia.
  - exact PreH50.
  - right. intros k Hk. apply PreH12. lia.
  - exact PreH64.
Qed.

Lemma proof_of_finish_challenge_return_wit_8 : finish_challenge_return_wit_8.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_return_wit_8_split_goal_1.
  - Goal_apply proof_of_finish_challenge_return_wit_8_split_goal_2.
  - Goal_apply proof_of_finish_challenge_return_wit_8_split_goal_3.
Qed.

Lemma proof_of_finish_challenge_return_wit_9_split_goal_1 : finish_challenge_return_wit_9_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (E : retval-1=right) by lia. rewrite E. lia.
Qed.

Lemma proof_of_finish_challenge_return_wit_9_split_goal_2 : finish_challenge_return_wit_9_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (E : retval-1=right) by lia. rewrite E. lia.
Qed.

Lemma proof_of_finish_challenge_return_wit_9_split_goal_3 : finish_challenge_return_wit_9_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (E : retval=right+1) by lia. rewrite E in *.
  replace (right+1-1) with right in * by lia.
  replace (power_2 + Znth right p 0 - Znth right p 0) with power_2 by lia.
  destruct (PreH43 (conj PreH41 PreH40)) as [[Hll Hpos] Hleftloss].
  destruct PreH52 as [Hs Htables].
  destruct Hs as [Hla [Hlp [Hlr [HlqLen [Hatt [Hp0 [Hpsum Hq]]]]]]].
  destruct (Hq (right+1) ltac:(lia)) as [Hrq [Hlq Hbounds]].
  replace (right+1-1) with right in Hrq by lia.
  specialize (PreH7 ltac:(lia)). rewrite Hrq in PreH7.
  eapply (trapped_interval_result__permanent_traps n a x power origin remaining left right position power_2 direction remaining_2).
  - exact PreH54.
  - exact PreH50.
  - lia.
  - lia.
  - lia.
  - exact Hleftloss.
  - lia.
  - left. split; assumption.
  - exact PreH60.
Qed.

Lemma proof_of_finish_challenge_return_wit_9 : finish_challenge_return_wit_9.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_return_wit_9_split_goal_1.
  - Goal_apply proof_of_finish_challenge_return_wit_9_split_goal_2.
  - Goal_apply proof_of_finish_challenge_return_wit_9_split_goal_3.
Qed.

Lemma proof_of_finish_challenge_return_wit_10_split_goal_1 : finish_challenge_return_wit_10_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  specialize (PreH5 (right+1) ltac:(lia)). lia.
Qed.

Lemma proof_of_finish_challenge_return_wit_10 : finish_challenge_return_wit_10.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_finish_challenge_return_wit_10_split_goal_1.
Qed.

Lemma proof_of_finish_challenge_return_wit_11_split_goal_1 : finish_challenge_return_wit_11_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  specialize (PreH5 (right+1) ltac:(lia)). lia.
Qed.

Lemma proof_of_finish_challenge_return_wit_11 : finish_challenge_return_wit_11.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_finish_challenge_return_wit_11_split_goal_1.
Qed.

Lemma proof_of_finish_challenge_return_wit_12_split_goal_1 : finish_challenge_return_wit_12_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  specialize (PreH5 (right+1) ltac:(lia)). lia.
Qed.

Lemma proof_of_finish_challenge_return_wit_12 : finish_challenge_return_wit_12.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_finish_challenge_return_wit_12_split_goal_1.
Qed.

Lemma proof_of_finish_challenge_return_wit_13_split_goal_1 : finish_challenge_return_wit_13_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  specialize (PreH5 (right+1) ltac:(lia)). lia.
Qed.

Lemma proof_of_finish_challenge_return_wit_13 : finish_challenge_return_wit_13.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_finish_challenge_return_wit_13_split_goal_1.
Qed.

Lemma proof_of_finish_challenge_return_wit_14_split_goal_1 : finish_challenge_return_wit_14_split_goal_1.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 destruct PreH55 as [HS [HRG [HLG HM]]].
 pose proof (right_power_bounds__right_final n a p rq lq power left right retval_2 power_2 HS ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH40) as HB. lia.
Qed.

Lemma proof_of_finish_challenge_return_wit_14_split_goal_2 : finish_challenge_return_wit_14_split_goal_2.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 destruct PreH55 as [HS [HRG [HLG HM]]].
 pose proof (right_power_bounds__right_final n a p rq lq power left right retval_2 power_2 HS ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH40) as HB. lia.
Qed.

Lemma proof_of_finish_challenge_return_wit_14_split_goal_3 : finish_challenge_return_wit_14_split_goal_3.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 replace direction with 1 in * by lia.
 destruct PreH55 as [HS [HRG [HLG HM]]].
 assert (Hwall : retval_2<retval) by lia.
 assert (HW : forall k, right<k<=retval_2 -> Znth k a 0<=power_2+sum(sublist (right+1) k a)).
 { eapply threshold_wins__right_final with (wall:=retval); eauto; lia. }
 eapply (right_return__right_final n a x p rq lq power origin remaining left right position power_2 remaining_2 retval_2).
 - exact HS.
 - exact PreH6.
 - exact PreH53.
 - lia.
 - lia.
 - lia.
 - lia.
 - exact PreH63.
 - exact PreH48.
 - intros Hrn. apply PreH50. lia.
 - exact HW.
 - exact PreH4.
 - exact PreH5.
Qed.

Lemma proof_of_finish_challenge_return_wit_14 : finish_challenge_return_wit_14.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_return_wit_14_split_goal_1.
  - Goal_apply proof_of_finish_challenge_return_wit_14_split_goal_2.
  - Goal_apply proof_of_finish_challenge_return_wit_14_split_goal_3.
Qed.

Lemma proof_of_finish_challenge_return_wit_15_split_goal_1 : finish_challenge_return_wit_15_split_goal_1.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 destruct PreH55 as [HS [HRG [HLG HM]]].
 pose proof (right_power_bounds__right_final n a p rq lq power left right retval_2 power_2 HS ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH40) as HB. lia.
Qed.

Lemma proof_of_finish_challenge_return_wit_15_split_goal_2 : finish_challenge_return_wit_15_split_goal_2.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 destruct PreH55 as [HS [HRG [HLG HM]]].
 pose proof (right_power_bounds__right_final n a p rq lq power left right retval_2 power_2 HS ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH40) as HB. lia.
Qed.

Lemma proof_of_finish_challenge_return_wit_15_split_goal_3 : finish_challenge_return_wit_15_split_goal_3.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 replace direction with 1 in * by lia.
 destruct PreH55 as [HS [HRG [HLG HM]]].
 assert (Hwall : retval_2<retval) by lia.
 assert (HW : forall k, right<k<=retval_2 -> Znth k a 0<=power_2+sum(sublist (right+1) k a)).
 { eapply threshold_wins__right_final with (wall:=retval); eauto; lia. }
 eapply (right_return__right_final n a x p rq lq power origin remaining left right position power_2 remaining_2 retval_2).
 - exact HS.
 - exact PreH6.
 - exact PreH53.
 - lia.
 - lia.
 - lia.
 - lia.
 - exact PreH63.
 - exact PreH48.
 - intros Hrn. apply PreH50. lia.
 - exact HW.
 - exact PreH4.
 - exact PreH5.
Qed.

Lemma proof_of_finish_challenge_return_wit_15 : finish_challenge_return_wit_15.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_return_wit_15_split_goal_1.
  - Goal_apply proof_of_finish_challenge_return_wit_15_split_goal_2.
  - Goal_apply proof_of_finish_challenge_return_wit_15_split_goal_3.
Qed.

Lemma proof_of_finish_challenge_return_wit_16_split_goal_1 : finish_challenge_return_wit_16_split_goal_1.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 destruct PreH56 as [HS [HRG [HLG HM]]].
 pose proof (right_power_bounds__right_final n a p rq lq power left right retval_2 power_2 HS ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH41) as HB. lia.
Qed.

Lemma proof_of_finish_challenge_return_wit_16_split_goal_2 : finish_challenge_return_wit_16_split_goal_2.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 destruct PreH56 as [HS [HRG [HLG HM]]].
 pose proof (right_power_bounds__right_final n a p rq lq power left right retval_2 power_2 HS ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH41) as HB. lia.
Qed.

Lemma proof_of_finish_challenge_return_wit_16_split_goal_3 : finish_challenge_return_wit_16_split_goal_3.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 replace direction with 1 in * by lia.
 destruct PreH56 as [HS [HRG [HLG HM]]].
 assert (Hwall : retval_2<retval).
 { destruct (Z_lt_ge_dec retval_2 retval); [assumption|]. specialize(PreH4 retval ltac:(lia)). lia. }
 assert (HW : forall k, right<k<=retval_2 -> Znth k a 0<=power_2+sum(sublist (right+1) k a)).
 { eapply threshold_wins__right_final with (wall:=retval); eauto; lia. }
 eapply (right_return__right_final n a x p rq lq power origin remaining left right position power_2 remaining_2 retval_2).
 - exact HS.
 - exact PreH6.
 - exact PreH54.
 - lia.
 - lia.
 - lia.
 - lia.
 - exact PreH64.
 - exact PreH49.
 - intros Hrn. apply PreH51. lia.
 - exact HW.
 - exact PreH4.
 - exact PreH5.
Qed.

Lemma proof_of_finish_challenge_return_wit_16 : finish_challenge_return_wit_16.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_return_wit_16_split_goal_1.
  - Goal_apply proof_of_finish_challenge_return_wit_16_split_goal_2.
  - Goal_apply proof_of_finish_challenge_return_wit_16_split_goal_3.
Qed.

Lemma proof_of_finish_challenge_return_wit_17_split_goal_1 : finish_challenge_return_wit_17_split_goal_1.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 destruct PreH56 as [HS [HRG [HLG HM]]].
 pose proof (right_power_bounds__right_final n a p rq lq power left right retval_2 power_2 HS ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH41) as HB. lia.
Qed.

Lemma proof_of_finish_challenge_return_wit_17_split_goal_2 : finish_challenge_return_wit_17_split_goal_2.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 destruct PreH56 as [HS [HRG [HLG HM]]].
 pose proof (right_power_bounds__right_final n a p rq lq power left right retval_2 power_2 HS ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH41) as HB. lia.
Qed.

Lemma proof_of_finish_challenge_return_wit_17_split_goal_3 : finish_challenge_return_wit_17_split_goal_3.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 replace direction with 1 in * by lia.
 destruct PreH56 as [HS [HRG [HLG HM]]].
 assert (Hwall : retval_2<retval).
 { destruct (Z_lt_ge_dec retval_2 retval); [assumption|]. specialize(PreH4 retval ltac:(lia)). lia. }
 assert (HW : forall k, right<k<=retval_2 -> Znth k a 0<=power_2+sum(sublist (right+1) k a)).
 { eapply threshold_wins__right_final with (wall:=retval); eauto; lia. }
 eapply (right_return__right_final n a x p rq lq power origin remaining left right position power_2 remaining_2 retval_2).
 - exact HS.
 - exact PreH6.
 - exact PreH54.
 - lia.
 - lia.
 - lia.
 - lia.
 - exact PreH64.
 - exact PreH49.
 - intros Hrn. apply PreH51. lia.
 - exact HW.
 - exact PreH4.
 - exact PreH5.
Qed.

Lemma proof_of_finish_challenge_return_wit_17 : finish_challenge_return_wit_17.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_return_wit_17_split_goal_1.
  - Goal_apply proof_of_finish_challenge_return_wit_17_split_goal_2.
  - Goal_apply proof_of_finish_challenge_return_wit_17_split_goal_3.
Qed.

Lemma proof_of_finish_challenge_return_wit_18_split_goal_1 : finish_challenge_return_wit_18_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: specialize (PreH4 (left-1) ltac:(lia)); lia.
Qed.

Lemma proof_of_finish_challenge_return_wit_18 : finish_challenge_return_wit_18.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_finish_challenge_return_wit_18_split_goal_1.
Qed.

Lemma proof_of_finish_challenge_return_wit_19_split_goal_1 : finish_challenge_return_wit_19_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with HT : DungeonTables _ _ _ _ _ _ _ _ |- _ =>
    pose proof (proj1 HT) as Hs end.
  pose proof (final_power_bounds__left_final n a p rq lq power power_2 left right (retval+1)
    Hs ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(assumption)) as Hbounds.
  lia.
Qed.

Lemma proof_of_finish_challenge_return_wit_19_split_goal_2 : finish_challenge_return_wit_19_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with HT : DungeonTables _ _ _ _ _ _ _ _ |- _ =>
    pose proof (proj1 HT) as Hs end.
  pose proof (final_power_bounds__left_final n a p rq lq power power_2 left right (retval+1)
    Hs ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(assumption)) as Hbounds.
  lia.
Qed.

Lemma proof_of_finish_challenge_return_wit_19_split_goal_3 : finish_challenge_return_wit_19_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst direction.
  eapply (left_rank_finish__left_final n a x p rq lq nr nl maximum_attack power origin remaining left right position power_2 remaining_2 retval).
  - exact PreH47.
  - exact PreH6.
  - exact PreH45.
  - lia.
  - lia.
  - lia.
  - lia.
  - lia.
  - exact PreH4.
  - exact PreH5.
  - intros Hleft. apply PreH43. lia.
  - exact PreH41.
  - left. lia.
  - exact PreH55.
Qed.

Lemma proof_of_finish_challenge_return_wit_19 : finish_challenge_return_wit_19.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_return_wit_19_split_goal_1.
  - Goal_apply proof_of_finish_challenge_return_wit_19_split_goal_2.
  - Goal_apply proof_of_finish_challenge_return_wit_19_split_goal_3.
Qed.

Lemma proof_of_finish_challenge_return_wit_20_split_goal_1 : finish_challenge_return_wit_20_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  specialize (PreH5 (right+1) ltac:(lia)). lia.
Qed.

Lemma proof_of_finish_challenge_return_wit_20 : finish_challenge_return_wit_20.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_finish_challenge_return_wit_20_split_goal_1.
Qed.

Lemma proof_of_finish_challenge_return_wit_21_split_goal_1 : finish_challenge_return_wit_21_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  specialize (PreH5 (right+1) ltac:(lia)). lia.
Qed.

Lemma proof_of_finish_challenge_return_wit_21 : finish_challenge_return_wit_21.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_finish_challenge_return_wit_21_split_goal_1.
Qed.

Lemma proof_of_finish_challenge_return_wit_22_split_goal_1 : finish_challenge_return_wit_22_split_goal_1.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 destruct PreH47 as [HS [HRG [HLG HM]]].
 pose proof (right_power_bounds__right_final n a p rq lq power left right retval power_2 HS ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH32) as HB. lia.
Qed.

Lemma proof_of_finish_challenge_return_wit_22_split_goal_2 : finish_challenge_return_wit_22_split_goal_2.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 destruct PreH47 as [HS [HRG [HLG HM]]].
 pose proof (right_power_bounds__right_final n a p rq lq power left right retval power_2 HS ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH32) as HB. lia.
Qed.

Lemma proof_of_finish_challenge_return_wit_22_split_goal_3 : finish_challenge_return_wit_22_split_goal_3.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 replace direction with 1 in * by lia.
 destruct PreH47 as [HS [HRG [HLG HM]]].
 assert (HW : forall k, right<k<=retval -> Znth k a 0<=power_2+sum(sublist (right+1) k a)).
 { eapply maximum_wins__right_final with (maximum:=maximum_attack); eauto; lia. }
 eapply (right_return__right_final n a x p rq lq power origin remaining left right position power_2 remaining_2 retval).
 - exact HS.
 - exact PreH6.
 - exact PreH45.
 - lia.
 - lia.
 - lia.
 - lia.
 - exact PreH55.
 - exact PreH40.
 - intros Hrn. apply PreH42. lia.
 - exact HW.
 - exact PreH4.
 - exact PreH5.
Qed.

Lemma proof_of_finish_challenge_return_wit_22 : finish_challenge_return_wit_22.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_return_wit_22_split_goal_1.
  - Goal_apply proof_of_finish_challenge_return_wit_22_split_goal_2.
  - Goal_apply proof_of_finish_challenge_return_wit_22_split_goal_3.
Qed.

Lemma proof_of_finish_challenge_return_wit_23_split_goal_1 : finish_challenge_return_wit_23_split_goal_1.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 destruct PreH47 as [HS [HRG [HLG HM]]].
 pose proof (right_power_bounds__right_final n a p rq lq power left right retval power_2 HS ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH32) as HB. lia.
Qed.

Lemma proof_of_finish_challenge_return_wit_23_split_goal_2 : finish_challenge_return_wit_23_split_goal_2.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 destruct PreH47 as [HS [HRG [HLG HM]]].
 pose proof (right_power_bounds__right_final n a p rq lq power left right retval power_2 HS ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH32) as HB. lia.
Qed.

Lemma proof_of_finish_challenge_return_wit_23_split_goal_3 : finish_challenge_return_wit_23_split_goal_3.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 replace direction with 1 in * by lia.
 destruct PreH47 as [HS [HRG [HLG HM]]].
 assert (HW : forall k, right<k<=retval -> Znth k a 0<=power_2+sum(sublist (right+1) k a)).
 { eapply maximum_wins__right_final with (maximum:=maximum_attack); eauto; lia. }
 eapply (right_return__right_final n a x p rq lq power origin remaining left right position power_2 remaining_2 retval).
 - exact HS.
 - exact PreH6.
 - exact PreH45.
 - lia.
 - lia.
 - lia.
 - lia.
 - exact PreH55.
 - exact PreH40.
 - intros Hrn. apply PreH42. lia.
 - exact HW.
 - exact PreH4.
 - exact PreH5.
Qed.

Lemma proof_of_finish_challenge_return_wit_23 : finish_challenge_return_wit_23.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_return_wit_23_split_goal_1.
  - Goal_apply proof_of_finish_challenge_return_wit_23_split_goal_2.
  - Goal_apply proof_of_finish_challenge_return_wit_23_split_goal_3.
Qed.

Lemma proof_of_finish_challenge_return_wit_24_split_goal_1 : finish_challenge_return_wit_24_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply interval_terminal__terminal_guards; [eassumption|eassumption|eassumption| | | | | | ]; try lia; intuition lia.
Qed.

Lemma proof_of_finish_challenge_return_wit_24 : finish_challenge_return_wit_24.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_finish_challenge_return_wit_24_split_goal_1.
Qed.

Lemma proof_of_finish_challenge_return_wit_25_split_goal_1 : finish_challenge_return_wit_25_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply interval_terminal__terminal_guards; [eassumption|eassumption|eassumption| | | | | | ]; try lia; intuition lia.
Qed.

Lemma proof_of_finish_challenge_return_wit_25 : finish_challenge_return_wit_25.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_finish_challenge_return_wit_25_split_goal_1.
Qed.

Lemma proof_of_finish_challenge_return_wit_26_split_goal_1 : finish_challenge_return_wit_26_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply interval_terminal__terminal_guards; [eassumption|eassumption|eassumption| | | | | | ]; try lia; intuition lia.
Qed.

Lemma proof_of_finish_challenge_return_wit_26 : finish_challenge_return_wit_26.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_finish_challenge_return_wit_26_split_goal_1.
Qed.

Lemma proof_of_finish_challenge_return_wit_27_split_goal_1 : finish_challenge_return_wit_27_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply interval_terminal__terminal_guards; [eassumption|eassumption|eassumption| | | | | | ]; try lia; intuition lia.
Qed.

Lemma proof_of_finish_challenge_return_wit_27 : finish_challenge_return_wit_27.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_finish_challenge_return_wit_27_split_goal_1.
Qed.

Lemma proof_of_finish_challenge_return_wit_28_split_goal_1 : finish_challenge_return_wit_28_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply interval_terminal__terminal_guards; [eassumption|eassumption|eassumption| | | | | | ]; try lia; intuition lia.
Qed.

Lemma proof_of_finish_challenge_return_wit_28 : finish_challenge_return_wit_28.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_finish_challenge_return_wit_28_split_goal_1.
Qed.

Lemma proof_of_finish_challenge_return_wit_29_split_goal_1 : finish_challenge_return_wit_29_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply interval_terminal__terminal_guards; [eassumption|eassumption|eassumption| | | | | | ]; try lia; intuition lia.
Qed.

Lemma proof_of_finish_challenge_return_wit_29 : finish_challenge_return_wit_29.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_finish_challenge_return_wit_29_split_goal_1.
Qed.

Lemma proof_of_finish_challenge_partial_solve_wit_21_pure_split_goal_1 : finish_challenge_partial_solve_wit_21_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: match goal with
  | H : DungeonTables _ _ _ _ _ _ _ _ |- _ =>
    destruct H as [HS [HR [HL HM]]];
    unfold DungeonSums in HS;
    destruct HS as [Ha [Hp [Hr [Hl [Haval [H0 [Hprefix Hreq]]]]]]];
    destruct (proj2 (Hprefix right ltac:(lia))) as [Hb0 Hb1];
    lia
  end.
Qed.

Lemma proof_of_finish_challenge_partial_solve_wit_21_pure_split_goal_2 : finish_challenge_partial_solve_wit_21_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: match goal with
  | H : DungeonTables _ _ _ _ _ _ _ _ |- _ =>
    destruct H as [HS [HR [HL HM]]];
    unfold DungeonSums in HS;
    destruct HS as [Ha [Hp [Hr [Hl [Haval [H0 [Hprefix Hreq]]]]]]];
    destruct (proj2 (Hprefix right ltac:(lia))) as [Hb0 Hb1];
    lia
  end.
Qed.

Lemma proof_of_finish_challenge_partial_solve_wit_21_pure_split_goal_3 : finish_challenge_partial_solve_wit_21_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: match goal with H : DungeonTables _ _ _ _ _ _ _ _ |- _ => exact (proj1 (proj2 H)) end.
Qed.

Lemma proof_of_finish_challenge_partial_solve_wit_21_pure : finish_challenge_partial_solve_wit_21_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_partial_solve_wit_21_pure_split_goal_1.
  - Goal_apply proof_of_finish_challenge_partial_solve_wit_21_pure_split_goal_2.
  - Goal_apply proof_of_finish_challenge_partial_solve_wit_21_pure_split_goal_3.
Qed.

Lemma proof_of_finish_challenge_partial_solve_wit_23_pure_split_goal_1 : finish_challenge_partial_solve_wit_23_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: match goal with
  | H : DungeonTables _ _ _ _ _ _ _ _ |- _ =>
    destruct H as [HS [HR [HL HM]]];
    unfold DungeonSums in HS;
    destruct HS as [Ha [Hp [Hr [Hl [Haval [H0 [Hprefix Hreq]]]]]]];
    destruct (proj2 (Hprefix right ltac:(lia))) as [Hb0 Hb1];
    lia
  end.
Qed.

Lemma proof_of_finish_challenge_partial_solve_wit_23_pure_split_goal_2 : finish_challenge_partial_solve_wit_23_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: match goal with
  | H : DungeonTables _ _ _ _ _ _ _ _ |- _ =>
    destruct H as [HS [HR [HL HM]]];
    unfold DungeonSums in HS;
    destruct HS as [Ha [Hp [Hr [Hl [Haval [H0 [Hprefix Hreq]]]]]]];
    destruct (proj2 (Hprefix right ltac:(lia))) as [Hb0 Hb1];
    lia
  end.
Qed.

Lemma proof_of_finish_challenge_partial_solve_wit_23_pure_split_goal_3 : finish_challenge_partial_solve_wit_23_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: match goal with H : DungeonTables _ _ _ _ _ _ _ _ |- _ => exact (proj1 (proj2 H)) end.
Qed.

Lemma proof_of_finish_challenge_partial_solve_wit_23_pure : finish_challenge_partial_solve_wit_23_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_partial_solve_wit_23_pure_split_goal_1.
  - Goal_apply proof_of_finish_challenge_partial_solve_wit_23_pure_split_goal_2.
  - Goal_apply proof_of_finish_challenge_partial_solve_wit_23_pure_split_goal_3.
Qed.

Lemma proof_of_finish_challenge_partial_solve_wit_55_pure_split_goal_1 : finish_challenge_partial_solve_wit_55_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: match goal with
  | H : DungeonTables _ _ _ _ _ _ _ _ |- _ =>
    destruct H as [HS [HR [HL HM]]];
    unfold DungeonSums in HS;
    destruct HS as [Ha [Hp [Hr [Hl [Haval [H0 [Hprefix Hreq]]]]]]];
    destruct (proj2 (Hprefix (left - 1) ltac:(lia))) as [Hb0 Hb1];
    lia
  end.
Qed.

Lemma proof_of_finish_challenge_partial_solve_wit_55_pure_split_goal_2 : finish_challenge_partial_solve_wit_55_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: match goal with
  | H : DungeonTables _ _ _ _ _ _ _ _ |- _ =>
    destruct H as [HS [HR [HL HM]]];
    unfold DungeonSums in HS;
    destruct HS as [Ha [Hp [Hr [Hl [Haval [H0 [Hprefix Hreq]]]]]]];
    destruct (proj2 (Hprefix (left - 1) ltac:(lia))) as [Hb0 Hb1];
    lia
  end.
Qed.

Lemma proof_of_finish_challenge_partial_solve_wit_55_pure_split_goal_3 : finish_challenge_partial_solve_wit_55_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: match goal with H : DungeonTables _ _ _ _ _ _ _ _ |- _ => exact (proj1 (proj2 (proj2 H))) end.
Qed.

Lemma proof_of_finish_challenge_partial_solve_wit_55_pure : finish_challenge_partial_solve_wit_55_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_finish_challenge_partial_solve_wit_55_pure_split_goal_1.
  - Goal_apply proof_of_finish_challenge_partial_solve_wit_55_pure_split_goal_2.
  - Goal_apply proof_of_finish_challenge_partial_solve_wit_55_pure_split_goal_3.
Qed.
