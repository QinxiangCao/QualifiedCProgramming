From SimpleC.Verification Require Import VCPrelude.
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
From SimpleC.EE.LLM_bench.NOIP.y2008.P1058 Require Import stereogram_goal.
From SimpleC.EE.LLM_bench.NOIP.y2008.P1058 Require Import stereogram_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2008.P1058.stereogram_lib.
Local Open Scope sac.

Lemma proof_of_cube_pixel_return_wit_1_split_goal_1 : cube_pixel_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hy : y = 5) by lia.
  assert (Hx : x = 3 \/ x = 4 \/ x = 5) by lia.
  subst y. destruct Hx as [Hx | [Hx | Hx]]; subst x; reflexivity.
Qed.

Lemma proof_of_cube_pixel_return_wit_1 : cube_pixel_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_cube_pixel_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_cube_pixel_return_wit_2_split_goal_1 : cube_pixel_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (y = 5) by lia. subst y. reflexivity.
Qed.

Lemma proof_of_cube_pixel_return_wit_2 : cube_pixel_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_cube_pixel_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_cube_pixel_return_wit_3_split_goal_1 : cube_pixel_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (y = 5) by lia. subst y. reflexivity.
Qed.

Lemma proof_of_cube_pixel_return_wit_3 : cube_pixel_return_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_cube_pixel_return_wit_3_split_goal_1.
Qed.

Lemma proof_of_cube_pixel_return_wit_4_split_goal_1 : cube_pixel_return_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hy : y = 5) by lia.
  assert (Hx : x = 0 \/ x = 1) by lia.
  subst y. destruct Hx as [Hx | Hx]; subst x; reflexivity.
Qed.

Lemma proof_of_cube_pixel_return_wit_4 : cube_pixel_return_wit_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_cube_pixel_return_wit_4_split_goal_1.
Qed.

Lemma proof_of_cube_pixel_return_wit_5_split_goal_1 : cube_pixel_return_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (x = 2 \/ x = 3 \/ x = 4) as Hx by lia.
  destruct Hx as [Hx | [Hx | Hx]]; subst x; reflexivity.
Qed.

Lemma proof_of_cube_pixel_return_wit_5 : cube_pixel_return_wit_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_cube_pixel_return_wit_5_split_goal_1.
Qed.

Lemma proof_of_cube_pixel_return_wit_6_split_goal_1 : cube_pixel_return_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_cube_pixel_return_wit_6 : cube_pixel_return_wit_6.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_cube_pixel_return_wit_6_split_goal_1.
Qed.

Lemma proof_of_cube_pixel_return_wit_7_split_goal_1 : cube_pixel_return_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_cube_pixel_return_wit_7 : cube_pixel_return_wit_7.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_cube_pixel_return_wit_7_split_goal_1.
Qed.

Lemma proof_of_cube_pixel_return_wit_8_split_goal_1 : cube_pixel_return_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_cube_pixel_return_wit_8 : cube_pixel_return_wit_8.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_cube_pixel_return_wit_8_split_goal_1.
Qed.

Lemma proof_of_cube_pixel_return_wit_9_split_goal_1 : cube_pixel_return_wit_9_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_cube_pixel_return_wit_9 : cube_pixel_return_wit_9.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_cube_pixel_return_wit_9_split_goal_1.
Qed.

Lemma proof_of_cube_pixel_return_wit_10_split_goal_1 : cube_pixel_return_wit_10_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hx : x = 5) by lia.
  subst x.
  all: vm_compute; reflexivity.
Qed.

Lemma proof_of_cube_pixel_return_wit_10 : cube_pixel_return_wit_10.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_cube_pixel_return_wit_10_split_goal_1.
Qed.

Lemma proof_of_cube_pixel_return_wit_11_split_goal_1 : cube_pixel_return_wit_11_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  all: vm_compute; reflexivity.
Qed.

Lemma proof_of_cube_pixel_return_wit_11 : cube_pixel_return_wit_11.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_cube_pixel_return_wit_11_split_goal_1.
Qed.

Lemma proof_of_cube_pixel_return_wit_12_split_goal_1 : cube_pixel_return_wit_12_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hx : x = 1 \/ x = 2 \/ x = 3) by lia.
  destruct Hx as [-> | [-> | ->]].
  all: vm_compute; reflexivity.
Qed.

Lemma proof_of_cube_pixel_return_wit_12 : cube_pixel_return_wit_12.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_cube_pixel_return_wit_12_split_goal_1.
Qed.

Lemma proof_of_cube_pixel_return_wit_13_split_goal_1 : cube_pixel_return_wit_13_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  all: vm_compute; reflexivity.
Qed.

Lemma proof_of_cube_pixel_return_wit_13 : cube_pixel_return_wit_13.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_cube_pixel_return_wit_13_split_goal_1.
Qed.

Lemma proof_of_cube_pixel_return_wit_14_split_goal_1 : cube_pixel_return_wit_14_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  all: vm_compute; reflexivity.
Qed.

Lemma proof_of_cube_pixel_return_wit_14 : cube_pixel_return_wit_14.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_cube_pixel_return_wit_14_split_goal_1.
Qed.

Lemma proof_of_cube_pixel_return_wit_15_split_goal_1 : cube_pixel_return_wit_15_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hx : x = 1 \/ x = 2 \/ x = 3 \/ x = 5) by lia.
  destruct Hx as [-> | [-> | [-> | ->]]]; vm_compute; reflexivity.
Qed.

Lemma proof_of_cube_pixel_return_wit_15 : cube_pixel_return_wit_15.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_cube_pixel_return_wit_15_split_goal_1.
Qed.

Lemma proof_of_cube_pixel_return_wit_16_split_goal_1 : cube_pixel_return_wit_16_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_cube_pixel_return_wit_16 : cube_pixel_return_wit_16.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_cube_pixel_return_wit_16_split_goal_1.
Qed.

Lemma proof_of_cube_pixel_return_wit_17_split_goal_1 : cube_pixel_return_wit_17_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_cube_pixel_return_wit_17 : cube_pixel_return_wit_17.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_cube_pixel_return_wit_17_split_goal_1.
Qed.

Lemma proof_of_cube_pixel_return_wit_18_split_goal_1 : cube_pixel_return_wit_18_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_cube_pixel_return_wit_18 : cube_pixel_return_wit_18.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_cube_pixel_return_wit_18_split_goal_1.
Qed.

Lemma proof_of_cube_pixel_return_wit_19_split_goal_1 : cube_pixel_return_wit_19_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (x = 1 \/ x = 2 \/ x = 3) as Hx by lia.
  destruct Hx as [Hx | [Hx | Hx]]; subst x; reflexivity.
Qed.

Lemma proof_of_cube_pixel_return_wit_19 : cube_pixel_return_wit_19.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_cube_pixel_return_wit_19_split_goal_1.
Qed.

Lemma proof_of_cube_pixel_return_wit_20_split_goal_1 : cube_pixel_return_wit_20_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto); reflexivity.
Qed.

Lemma proof_of_cube_pixel_return_wit_20 : cube_pixel_return_wit_20.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_cube_pixel_return_wit_20_split_goal_1.
Qed.

Lemma proof_of_cube_pixel_return_wit_21_split_goal_1 : cube_pixel_return_wit_21_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto); reflexivity.
Qed.

Lemma proof_of_cube_pixel_return_wit_21 : cube_pixel_return_wit_21.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_cube_pixel_return_wit_21_split_goal_1.
Qed.

Lemma proof_of_cube_pixel_return_wit_22_split_goal_1 : cube_pixel_return_wit_22_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto); reflexivity.
Qed.

Lemma proof_of_cube_pixel_return_wit_22 : cube_pixel_return_wit_22.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_cube_pixel_return_wit_22_split_goal_1.
Qed.

Lemma proof_of_cube_pixel_return_wit_23_split_goal_1 : cube_pixel_return_wit_23_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (x = 6) as Hx by lia.
  subst x; reflexivity.
Qed.

Lemma proof_of_cube_pixel_return_wit_23 : cube_pixel_return_wit_23.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_cube_pixel_return_wit_23_split_goal_1.
Qed.

Lemma proof_of_cube_pixel_return_wit_24_split_goal_1 : cube_pixel_return_wit_24_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hx : x = 1 \/ x = 2 \/ x = 3) by lia.
  destruct Hx as [-> | [-> | ->]]; vm_compute; reflexivity.
Qed.

Lemma proof_of_cube_pixel_return_wit_24 : cube_pixel_return_wit_24.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_cube_pixel_return_wit_24_split_goal_1.
Qed.

Lemma proof_of_cube_pixel_return_wit_25_split_goal_1 : cube_pixel_return_wit_25_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: vm_compute; reflexivity.
Qed.

Lemma proof_of_cube_pixel_return_wit_25 : cube_pixel_return_wit_25.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_cube_pixel_return_wit_25_split_goal_1.
Qed.

Lemma proof_of_cube_pixel_return_wit_26_split_goal_1 : cube_pixel_return_wit_26_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: vm_compute; reflexivity.
Qed.

Lemma proof_of_cube_pixel_return_wit_26 : cube_pixel_return_wit_26.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_cube_pixel_return_wit_26_split_goal_1.
Qed.

Lemma proof_of_cube_pixel_return_wit_27_split_goal_1 : cube_pixel_return_wit_27_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hx : x = 5 \/ x = 6) by lia.
  destruct Hx as [-> | ->]; vm_compute; reflexivity.
Qed.

Lemma proof_of_cube_pixel_return_wit_27 : cube_pixel_return_wit_27.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_cube_pixel_return_wit_27_split_goal_1.
Qed.

Lemma proof_of_stereo_cube_entail_wit_1_split_goal_1 : stereo_cube_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  unfold SpriteOverlaySized. intros q Hq. cbn zeta.
  destruct (0 <=? q mod width - x)%Z eqn:Hdx0; [|reflexivity].
  destruct (q mod width - x <? 7)%Z eqn:Hdx7; [|reflexivity].
  destruct (0 <=? q / width - y)%Z eqn:Hdy0; [|reflexivity].
  destruct (q / width - y <? 6)%Z eqn:Hdy6; [|reflexivity].
  apply Z.leb_le in Hdx0. apply Z.leb_le in Hdy0.
  assert (Hprogress : (7 * (q / width - y) + (q mod width - x) <? 7 * 0)%Z = false).
  { apply Z.ltb_ge. lia. }
  rewrite Hprogress. reflexivity.
Qed.

Lemma proof_of_stereo_cube_entail_wit_1 : stereo_cube_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_stereo_cube_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_stereo_cube_entail_wit_2_split_goal_1 : stereo_cube_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  replace (7 * dy + 0) with (7 * dy) by lia.
  exact PreH14.
Qed.

Lemma proof_of_stereo_cube_entail_wit_2 : stereo_cube_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_stereo_cube_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_stereo_cube_entail_wit_3_split_goal_1 : stereo_cube_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
Qed.

Lemma proof_of_stereo_cube_entail_wit_3 : stereo_cube_entail_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_stereo_cube_entail_wit_3_split_goal_1.
Qed.

Lemma proof_of_stereo_cube_entail_wit_4_1_split_goal_1 : stereo_cube_entail_wit_4_1_split_goal_1.
Proof. LLM_pre_process ltac:(lia). eapply overlay_write_sized__reuse_core; eauto; lia. Qed.

Lemma proof_of_stereo_cube_entail_wit_4_1_split_goal_2 : stereo_cube_entail_wit_4_1_split_goal_2.
Proof. LLM_pre_process ltac:(lia). rewrite Zlength_replace_Znth; auto. Qed.

Lemma proof_of_stereo_cube_entail_wit_4_1 : stereo_cube_entail_wit_4_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_stereo_cube_entail_wit_4_1_split_goal_1.
  - Goal_apply proof_of_stereo_cube_entail_wit_4_1_split_goal_2.
Qed.

Lemma proof_of_stereo_cube_entail_wit_4_2_split_goal_1 : stereo_cube_entail_wit_4_2_split_goal_1.
Proof. LLM_pre_process ltac:(lia). eapply overlay_skip_sized__reuse_core; eauto; lia. Qed.

Lemma proof_of_stereo_cube_entail_wit_4_2 : stereo_cube_entail_wit_4_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_stereo_cube_entail_wit_4_2_split_goal_1.
Qed.

Lemma proof_of_stereo_cube_entail_wit_5_split_goal_1 : stereo_cube_entail_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  replace (7 * (dy + 1)) with (7 * dy + dx) by lia.
  exact PreH16.
Qed.

Lemma proof_of_stereo_cube_entail_wit_5 : stereo_cube_entail_wit_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_stereo_cube_entail_wit_5_split_goal_1.
Qed.

Lemma proof_of_stereo_cube_return_wit_1_split_goal_1 : stereo_cube_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  replace 42 with (7 * dy) by lia.
  exact PreH14.
Qed.

Lemma proof_of_stereo_cube_return_wit_1 : stereo_cube_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_stereo_cube_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_stereo_height_safety_wit_4_split_goal_1 : stereo_height_safety_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hrow : Znth i hs inhabitant = Znth i hs (@nil Z)).
  { unfold Znth. apply nth_indep.
    rewrite Zlength_correct in PreH6. lia. }
  rewrite Hrow.
  pose proof (PreH8 i j ltac:(lia)) as Hcell.
  apply derivable1s_coq_prop_r. lia.
Qed.

Lemma proof_of_stereo_height_safety_wit_4_split_goal_2 : stereo_height_safety_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hrow : Znth i hs inhabitant = Znth i hs (@nil Z)).
  { unfold Znth. apply nth_indep.
    rewrite Zlength_correct in PreH6. lia. }
  rewrite Hrow.
  pose proof (PreH8 i j ltac:(lia)) as Hcell.
  apply derivable1s_coq_prop_r. lia.
Qed.

Lemma proof_of_stereo_height_safety_wit_4 : stereo_height_safety_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_stereo_height_safety_wit_4_split_goal_1.
  - Goal_apply proof_of_stereo_height_safety_wit_4_split_goal_2.
Qed.

Lemma proof_of_stereo_height_safety_wit_5_split_goal_1 : stereo_height_safety_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hrow : Znth i hs inhabitant = Znth i hs (@nil Z)).
  { unfold Znth. apply nth_indep.
    rewrite Zlength_correct in PreH6. lia. }
  rewrite Hrow.
  pose proof (PreH8 i j ltac:(lia)) as Hcell.
  apply derivable1s_coq_prop_r. lia.
Qed.

Lemma proof_of_stereo_height_safety_wit_5_split_goal_2 : stereo_height_safety_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hrow : Znth i hs inhabitant = Znth i hs (@nil Z)).
  { unfold Znth. apply nth_indep.
    rewrite Zlength_correct in PreH6. lia. }
  rewrite Hrow.
  pose proof (PreH8 i j ltac:(lia)) as Hcell.
  apply derivable1s_coq_prop_r. lia.
Qed.

Lemma proof_of_stereo_height_safety_wit_5 : stereo_height_safety_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_stereo_height_safety_wit_5_split_goal_1.
  - Goal_apply proof_of_stereo_height_safety_wit_5_split_goal_2.
Qed.

Lemma proof_of_stereo_height_safety_wit_9_split_goal_1 : stereo_height_safety_wit_9_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hrow : Znth i hs inhabitant = Znth i hs (@nil Z)).
  { unfold Znth. apply nth_indep.
    rewrite Zlength_correct in PreH6. lia. }
  rewrite Hrow.
  pose proof (PreH8 i j ltac:(lia)) as Hcell.
  apply derivable1s_coq_prop_r. lia.
Qed.

Lemma proof_of_stereo_height_safety_wit_9_split_goal_2 : stereo_height_safety_wit_9_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hrow : Znth i hs inhabitant = Znth i hs (@nil Z)).
  { unfold Znth. apply nth_indep.
    rewrite Zlength_correct in PreH6. lia. }
  rewrite Hrow.
  pose proof (PreH8 i j ltac:(lia)) as Hcell.
  apply derivable1s_coq_prop_r. lia.
Qed.

Lemma proof_of_stereo_height_safety_wit_9 : stereo_height_safety_wit_9.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_stereo_height_safety_wit_9_split_goal_1.
  - Goal_apply proof_of_stereo_height_safety_wit_9_split_goal_2.
Qed.

Lemma proof_of_stereo_height_entail_wit_1_split_goal_1 : stereo_height_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  apply scene_height_empty__reuse_core.
Qed.

Lemma proof_of_stereo_height_entail_wit_1 : stereo_height_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_stereo_height_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_stereo_height_entail_wit_2_split_goal_1 : stereo_height_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite Z.add_0_r. assumption.
Qed.

Lemma proof_of_stereo_height_entail_wit_2 : stereo_height_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_stereo_height_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_stereo_height_entail_wit_3_1_split_goal_1 : stereo_height_entail_wit_3_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hrow : Znth i hs inhabitant = Znth i hs nil).
  { apply Znth_indep. rewrite PreH9. lia. }
  rewrite Hrow in *.  pose proof (height_extend__height_updates hs m n i j height
    ltac:(lia) ltac:(lia) ltac:(lia) PreH18) as Hextend.
  rewrite Z.max_r in Hextend by lia.
  dump_pre_spatial.
  replace (i*n+(j+1)) with (i*n+j+1) by ring.
  exact Hextend.
Qed.

Lemma proof_of_stereo_height_entail_wit_3_1_split_goal_2 : stereo_height_entail_wit_3_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hrow : Znth i hs inhabitant = Znth i hs nil).
  { apply Znth_indep. rewrite PreH9. lia. }
  rewrite Hrow in *.  pose proof (PreH11 i j ltac:(lia)) as Hcell.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_stereo_height_entail_wit_3_1_split_goal_spatial : stereo_height_entail_wit_3_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hrow : Znth i hs inhabitant = Znth i hs nil).
  { apply Znth_indep. rewrite PreH9. lia. }
  rewrite Hrow in *.  replace (heights+(i*n+j)*sizeof(INT)) with
    ((heights+i*n*sizeof(INT))+j*sizeof(INT)) by ring.
  sep_apply_l_atomic (IntArray.missing_i_merge_to_full
    (heights+i*n*sizeof(INT)) j n
    (Znth j (Znth i hs nil) 0) (Znth i hs nil) ltac:(lia)).
  rewrite replace_Znth_Znth.
  change (IntArray2.ElemArray.full (IntArray2.row_addr heights n i)
    n (Znth i hs nil) ** IntArray2.missing_i heights i 0 m n hs
    |-- IntArray2.full heights m n hs).
  sep_apply_l_atomic (IntArray2.missing_i_merge_to_full
    heights i m n hs (Znth i hs nil) ltac:(lia)).
  rewrite replace_Znth_Znth.
  cancel (IntArray2.full heights m n hs).
Qed.

Lemma proof_of_stereo_height_entail_wit_3_1 : stereo_height_entail_wit_3_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_stereo_height_entail_wit_3_1_split_goal_spatial.
  - Goal_apply proof_of_stereo_height_entail_wit_3_1_split_goal_1.
  - Goal_apply proof_of_stereo_height_entail_wit_3_1_split_goal_2.
Qed.

Lemma proof_of_stereo_height_entail_wit_3_2_split_goal_1 : stereo_height_entail_wit_3_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hrow : Znth i hs inhabitant = Znth i hs nil).
  { apply Znth_indep. rewrite PreH9. lia. }
  rewrite Hrow in *.  pose proof (height_extend__height_updates hs m n i j height
    ltac:(lia) ltac:(lia) ltac:(lia) PreH18) as Hextend.
  rewrite Z.max_l in Hextend by lia.
  dump_pre_spatial.
  replace (i*n+(j+1)) with (i*n+j+1) by ring.
  exact Hextend.
Qed.

Lemma proof_of_stereo_height_entail_wit_3_2_split_goal_spatial : stereo_height_entail_wit_3_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hrow : Znth i hs inhabitant = Znth i hs nil).
  { apply Znth_indep. rewrite PreH9. lia. }
  rewrite Hrow in *.  replace (heights+(i*n+j)*sizeof(INT)) with
    ((heights+i*n*sizeof(INT))+j*sizeof(INT)) by ring.
  sep_apply_l_atomic (IntArray.missing_i_merge_to_full
    (heights+i*n*sizeof(INT)) j n
    (Znth j (Znth i hs nil) 0) (Znth i hs nil) ltac:(lia)).
  rewrite replace_Znth_Znth.
  change (IntArray2.ElemArray.full (IntArray2.row_addr heights n i)
    n (Znth i hs nil) ** IntArray2.missing_i heights i 0 m n hs
    |-- IntArray2.full heights m n hs).
  sep_apply_l_atomic (IntArray2.missing_i_merge_to_full
    heights i m n hs (Znth i hs nil) ltac:(lia)).
  rewrite replace_Znth_Znth.
  cancel (IntArray2.full heights m n hs).
Qed.

Lemma proof_of_stereo_height_entail_wit_3_2 : stereo_height_entail_wit_3_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_stereo_height_entail_wit_3_2_split_goal_spatial.
  - Goal_apply proof_of_stereo_height_entail_wit_3_2_split_goal_1.
Qed.

Lemma proof_of_stereo_height_entail_wit_4_split_goal_1 : stereo_height_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  assert (j = n) by lia. subst j.
  replace ((i+1)*n) with (i*n+n) by ring.
  assumption.
Qed.

Lemma proof_of_stereo_height_entail_wit_4 : stereo_height_entail_wit_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_stereo_height_entail_wit_4_split_goal_1.
Qed.

Lemma proof_of_stereo_height_return_wit_1_split_goal_1 : stereo_height_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  assert (i = m) by lia. subst i. assumption.
Qed.

Lemma proof_of_stereo_height_return_wit_1_split_goal_2 : stereo_height_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  assert (i = m) by lia. subst i.
  assert (Hcells : forall a b, 0 <= a < m -> 0 <= b < n ->
    1 <= Znth b (Znth a hs nil) 0 <= 100).
  { intros a b Ha Hb. apply PreH8. lia. }
  destruct (scene_height_extrema__final_scene hs m n height
    ltac:(lia) ltac:(lia) Hcells PreH13) as [Hupper Hpeak].
  pose proof (Hupper 0 0 ltac:(lia) ltac:(lia)).
  pose proof (Hcells 0 0 ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma proof_of_stereo_height_return_wit_1 : stereo_height_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_stereo_height_return_wit_1_split_goal_1.
  - Goal_apply proof_of_stereo_height_return_wit_1_split_goal_2.
Qed.

Lemma proof_of_stereo_render_safety_wit_18_split_goal_1 : stereo_render_safety_wit_18_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite (Znth_indep hs i inhabitant nil ltac:(lia)) in PreH1.
  pose proof (PreH9 i j ltac:(lia)) as Hcell.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_stereo_render_safety_wit_18_split_goal_2 : stereo_render_safety_wit_18_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
Qed.

Lemma proof_of_stereo_render_safety_wit_18 : stereo_render_safety_wit_18.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_stereo_render_safety_wit_18_split_goal_1.
  - Goal_apply proof_of_stereo_render_safety_wit_18_split_goal_2.
Qed.

Lemma proof_of_stereo_render_safety_wit_19_split_goal_1 : stereo_render_safety_wit_19_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite (Znth_indep hs i inhabitant nil ltac:(lia)) in PreH1.
  pose proof (PreH9 i j ltac:(lia)) as Hcell.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_stereo_render_safety_wit_19_split_goal_2 : stereo_render_safety_wit_19_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
Qed.

Lemma proof_of_stereo_render_safety_wit_19 : stereo_render_safety_wit_19.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_stereo_render_safety_wit_19_split_goal_1.
  - Goal_apply proof_of_stereo_render_safety_wit_19_split_goal_2.
Qed.

Lemma proof_of_stereo_render_entail_wit_1_split_goal_1 : stereo_render_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || assumption || reflexivity).
Qed.

Lemma proof_of_stereo_render_entail_wit_1_split_goal_2 : stereo_render_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || assumption || reflexivity).
Qed.

Lemma proof_of_stereo_render_entail_wit_1 : stereo_render_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_stereo_render_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_stereo_render_entail_wit_1_split_goal_2.
Qed.

Lemma proof_of_stereo_render_entail_wit_2_split_goal_1 : stereo_render_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  destruct (Z_lt_dec q i).
  - rewrite app_Znth1 by lia. apply PreH16. lia.
  - assert (q = i) by lia. subst q.
    rewrite app_Znth2 by lia.
    replace (i - Zlength done) with 0 by lia.
    rewrite Znth0_cons. reflexivity.
Qed.

Lemma proof_of_stereo_render_entail_wit_2_split_goal_2 : stereo_render_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  all: rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
Qed.

Lemma proof_of_stereo_render_entail_wit_2 : stereo_render_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_stereo_render_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_stereo_render_entail_wit_2_split_goal_2.
Qed.

Lemma proof_of_stereo_render_entail_wit_3_split_goal_1 : stereo_render_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(assumption).
  assert (Hi : i = (4*n+2*m+1)*height).
  { rewrite <- PreH6. lia. }
  unfold SceneCanvasSized.
  intros q Hq.
  unfold ScenePixel.
  left. split.
  - apply PreH16. rewrite Hi. exact Hq.
  - intros a b c Hb Hcover.
    unfold CubeBefore in Hb.
    unfold CubeCovers in Hcover.
    destruct Hcover as [Ha [Hbb [Hc _]]].
    destruct Hb as [Hb | [Hb [Hj | [Hj Hz]]]]; lia.
Qed.

Lemma proof_of_stereo_render_entail_wit_3 : stereo_render_entail_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_stereo_render_entail_wit_3_split_goal_1.
Qed.

Lemma proof_of_stereo_render_entail_wit_5_split_goal_1 : stereo_render_entail_wit_5_split_goal_1.
Proof. LLM_pre_process ltac:(lia). pose proof (PreH9 i j ltac:(lia)) as Hcell. lia. Qed.

Lemma proof_of_stereo_render_entail_wit_5 : stereo_render_entail_wit_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_stereo_render_entail_wit_5_split_goal_1.
Qed.

Lemma proof_of_stereo_render_entail_wit_6_split_goal_1 : stereo_render_entail_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hrow : Znth i hs inhabitant = Znth i hs nil).
  { apply Znth_indep. rewrite PreH11. lia. }
  rewrite Hrow in PreH5.
  dump_pre_spatial.
  subst width.
  eapply scene_overlay_step_sized__reuse_core; eauto; lia.
Qed.

Lemma proof_of_stereo_render_entail_wit_6_split_goal_spatial : stereo_render_entail_wit_6_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hrow : Znth i hs inhabitant = Znth i hs nil).
  { apply Znth_indep. rewrite PreH11. lia. }
  rewrite Hrow.
  replace (heights + (i*n+j)*sizeof(INT)) with
    ((heights+i*n*sizeof(INT))+j*sizeof(INT)) by ring.
  sep_apply_l_atomic (IntArray.missing_i_merge_to_full
    (heights+i*n*sizeof(INT)) j n
    (Znth j (Znth i hs nil) 0) (Znth i hs nil)).
  - dump_pre_spatial. lia.
  - rewrite replace_Znth_Znth.
    change (IntArray2.ElemArray.full (IntArray2.row_addr heights n i) n (Znth i hs nil) **
      IntArray2.missing_i heights i 0 m n hs |-- IntArray2.full heights m n hs).
    sep_apply_l_atomic (IntArray2.missing_i_merge_to_full heights i m n hs (Znth i hs nil)).
    + dump_pre_spatial. lia.
    + rewrite replace_Znth_Znth. cancel (IntArray2.full heights m n hs).
Qed.

Lemma proof_of_stereo_render_entail_wit_6 : stereo_render_entail_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_stereo_render_entail_wit_6_split_goal_spatial.
  - Goal_apply proof_of_stereo_render_entail_wit_6_split_goal_1.
Qed.

Lemma proof_of_stereo_render_entail_wit_7_split_goal_1 : stereo_render_entail_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (HR : Znth i hs inhabitant = Znth i hs nil).
  { apply Znth_indep. lia. }
  rewrite HR in *.
  assert (HZ : z = Znth j (Znth i hs nil) 0) by lia.
  rewrite <- PreH8.
  eapply scene_column_exit_sized__reuse_core; eassumption.
Qed.

Lemma proof_of_stereo_render_entail_wit_7_split_goal_spatial : stereo_render_entail_wit_7_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (HR : Znth i hs inhabitant = Znth i hs nil).
  { apply Znth_indep. lia. }
  rewrite HR.
  replace (heights + (i * n + j) * sizeof(INT))
    with ((heights + i * n * sizeof(INT)) + j * sizeof(INT)) by ring.
  sep_apply_l_atomic (IntArray.missing_i_merge_to_full
    (heights + i * n * sizeof(INT)) j n
    (Znth j (Znth i hs nil) 0) (Znth i hs nil) ltac:(lia)).
  rewrite replace_Znth_Znth.
  change (IntArray2.ElemArray.full (IntArray2.row_addr heights n i)
    n (Znth i hs nil) ** IntArray2.missing_i heights i 0 m n hs
    |-- IntArray2.full heights m n hs).
  sep_apply_l_atomic (IntArray2.missing_i_merge_to_full
    heights i m n hs (Znth i hs nil) ltac:(lia)).
  rewrite replace_Znth_Znth.
  cancel.
Qed.

Lemma proof_of_stereo_render_entail_wit_7 : stereo_render_entail_wit_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_stereo_render_entail_wit_7_split_goal_spatial.
  - Goal_apply proof_of_stereo_render_entail_wit_7_split_goal_1.
Qed.

Lemma proof_of_stereo_render_entail_wit_8_split_goal_1 : stereo_render_entail_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (HJ : j = n) by lia.
  subst j. rewrite <- PreH6.
  apply scene_row_exit_sized__reuse_core. assumption.
Qed.

Lemma proof_of_stereo_render_entail_wit_8 : stereo_render_entail_wit_8.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_stereo_render_entail_wit_8_split_goal_1.
Qed.

Lemma proof_of_stereo_render_return_wit_1 : stereo_render_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hi : i = m) by lia.
  subst i width.
  assert (Hs : StereogramSized hs out m n height).
  { apply scene_rectangle_sized__final_result; try assumption; try lia.
    intros a b Ha Hb. apply PreH9. lia. }
  Exists out.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. exact Hs.
    + dump_pre_spatial. exact PreH15.
Qed.

Lemma proof_of_stereo_render_partial_solve_wit_3_pure_split_goal_1 : stereo_render_partial_solve_wit_3_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite (Znth_indep hs i inhabitant nil ltac:(lia)) in PreH17.
  destruct (scene_height_extrema__final_scene hs m n height
    PreH18 PreH20 ltac:(intros; apply PreH25; lia) PreH34) as [Htop _].
  specialize (Htop i j ltac:(lia) ltac:(lia)).
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_stereo_render_partial_solve_wit_3_pure : stereo_render_partial_solve_wit_3_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_stereo_render_partial_solve_wit_3_pure_split_goal_1.
Qed.
