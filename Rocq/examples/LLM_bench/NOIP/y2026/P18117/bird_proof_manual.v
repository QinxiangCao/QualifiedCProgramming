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
From SimpleC.EE.LLM_bench.NOIP.y2026.P18117 Require Import bird_goal.
From SimpleC.EE.LLM_bench.NOIP.y2026.P18117 Require Import bird_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2026.P18117.bird_lib.
Local Open Scope sac.

Lemma proof_of_mod_power_entail_wit_1_split_goal_1 : mod_power_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold ModularPowerProgress.
  rewrite Z.mul_1_l.
  reflexivity.
Qed.

Lemma proof_of_mod_power_entail_wit_1 : mod_power_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mod_power_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_mod_power_entail_wit_2_1_split_goal_1 : mod_power_entail_wit_2_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.rem_mod_nonneg in PreH1 by lia.
  rewrite !Z.rem_mod_nonneg by nia.
  rewrite zdiv_equiv by lia.
  eapply modular_power_progress_odd_step__loop_transitions; eauto; lia.
Qed.

Lemma proof_of_mod_power_entail_wit_2_1_split_goal_2 : mod_power_entail_wit_2_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite zdiv_equiv by lia.
  pose proof (Z.div_le_upper_bound exponent_2 2 exponent_2 ltac:(lia) ltac:(lia)) as Hhalf.
  lia.
Qed.

Lemma proof_of_mod_power_entail_wit_2_1_split_goal_3 : mod_power_entail_wit_2_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite zdiv_equiv by lia.
  apply Z.div_pos; lia.
Qed.

Lemma proof_of_mod_power_entail_wit_2_1_split_goal_4 : mod_power_entail_wit_2_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.rem_mod_nonneg by nia.
  pose proof (Z.mod_pos_bound (answer * base_2) 1000000007 ltac:(lia)) as Hmod.
  lia.
Qed.

Lemma proof_of_mod_power_entail_wit_2_1_split_goal_5 : mod_power_entail_wit_2_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.rem_mod_nonneg by nia.
  pose proof (Z.mod_pos_bound (answer * base_2) 1000000007 ltac:(lia)) as Hmod.
  lia.
Qed.

Lemma proof_of_mod_power_entail_wit_2_1_split_goal_6 : mod_power_entail_wit_2_1_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.rem_mod_nonneg by nia.
  pose proof (Z.mod_pos_bound (base_2 * base_2) 1000000007 ltac:(lia)) as Hmod.
  lia.
Qed.

Lemma proof_of_mod_power_entail_wit_2_1_split_goal_7 : mod_power_entail_wit_2_1_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.rem_mod_nonneg by nia.
  pose proof (Z.mod_pos_bound (base_2 * base_2) 1000000007 ltac:(lia)) as Hmod.
  lia.
Qed.

Lemma proof_of_mod_power_entail_wit_2_1 : mod_power_entail_wit_2_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mod_power_entail_wit_2_1_split_goal_1.
  - Goal_apply proof_of_mod_power_entail_wit_2_1_split_goal_2.
  - Goal_apply proof_of_mod_power_entail_wit_2_1_split_goal_3.
  - Goal_apply proof_of_mod_power_entail_wit_2_1_split_goal_4.
  - Goal_apply proof_of_mod_power_entail_wit_2_1_split_goal_5.
  - Goal_apply proof_of_mod_power_entail_wit_2_1_split_goal_6.
  - Goal_apply proof_of_mod_power_entail_wit_2_1_split_goal_7.
Qed.

Lemma proof_of_mod_power_entail_wit_2_2_split_goal_1 : mod_power_entail_wit_2_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.rem_mod_nonneg in PreH1 by lia.
  rewrite !Z.rem_mod_nonneg by nia.
  rewrite zdiv_equiv by lia.
  pose proof (Z.mod_pos_bound exponent_2 2 ltac:(lia)) as Hparity.
  assert (exponent_2 mod 2 = 0) by lia.
  eapply modular_power_progress_even_step__loop_transitions; eauto; lia.
Qed.

Lemma proof_of_mod_power_entail_wit_2_2_split_goal_2 : mod_power_entail_wit_2_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite zdiv_equiv by lia.
  pose proof (Z.div_le_upper_bound exponent_2 2 exponent_2 ltac:(lia) ltac:(lia)) as Hhalf.
  lia.
Qed.

Lemma proof_of_mod_power_entail_wit_2_2_split_goal_3 : mod_power_entail_wit_2_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite zdiv_equiv by lia.
  apply Z.div_pos; lia.
Qed.

Lemma proof_of_mod_power_entail_wit_2_2_split_goal_4 : mod_power_entail_wit_2_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.rem_mod_nonneg by nia.
  pose proof (Z.mod_pos_bound (base_2 * base_2) 1000000007 ltac:(lia)) as Hmod.
  lia.
Qed.

Lemma proof_of_mod_power_entail_wit_2_2_split_goal_5 : mod_power_entail_wit_2_2_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.rem_mod_nonneg by nia.
  pose proof (Z.mod_pos_bound (base_2 * base_2) 1000000007 ltac:(lia)) as Hmod.
  lia.
Qed.

Lemma proof_of_mod_power_entail_wit_2_2 : mod_power_entail_wit_2_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mod_power_entail_wit_2_2_split_goal_1.
  - Goal_apply proof_of_mod_power_entail_wit_2_2_split_goal_2.
  - Goal_apply proof_of_mod_power_entail_wit_2_2_split_goal_3.
  - Goal_apply proof_of_mod_power_entail_wit_2_2_split_goal_4.
  - Goal_apply proof_of_mod_power_entail_wit_2_2_split_goal_5.
Qed.

Lemma proof_of_mod_power_return_wit_1_split_goal_1 : mod_power_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold ModularPowerProgress in PreH11.
  unfold ModularPower.
  rewrite PreH12, Z.pow_0_r, Z.mul_1_r in PreH11.
  rewrite Z.mod_small in PreH11 by lia.
  exact PreH11.
Qed.

Lemma proof_of_mod_power_return_wit_1 : mod_power_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mod_power_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_count_echoes_safety_wit_12_split_goal_1 : count_echoes_safety_wit_12_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  unfold BirdPowers in PreH20.
  pose proof (PreH20 (i - 1) ltac:(lia)) as [_ [_ [_ [Hps [Hips Hsums]]]]].
  destruct Hps as [Hlo Hhi].
  nia.
Qed.

Lemma proof_of_count_echoes_safety_wit_12_split_goal_2 : count_echoes_safety_wit_12_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  unfold BirdPowers in PreH20.
  pose proof (PreH20 (i - 1) ltac:(lia)) as [_ [_ [_ [Hps [Hips Hsums]]]]].
  destruct Hps as [Hlo Hhi].
  nia.
Qed.

Lemma proof_of_count_echoes_safety_wit_12 : count_echoes_safety_wit_12.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_echoes_safety_wit_12_split_goal_1.
  - Goal_apply proof_of_count_echoes_safety_wit_12_split_goal_2.
Qed.

Lemma proof_of_count_echoes_safety_wit_17_split_goal_1 : count_echoes_safety_wit_17_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  unfold BirdPowers in PreH20.
  pose proof (PreH20 (i - 1) ltac:(lia)) as [_ [_ [_ [Hps [Hips Hsums]]]]].
  destruct Hips as [Hlo Hhi].
  nia.
Qed.

Lemma proof_of_count_echoes_safety_wit_17_split_goal_2 : count_echoes_safety_wit_17_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  unfold BirdPowers in PreH20.
  pose proof (PreH20 (i - 1) ltac:(lia)) as [_ [_ [_ [Hps [Hips Hsums]]]]].
  destruct Hips as [Hlo Hhi].
  nia.
Qed.

Lemma proof_of_count_echoes_safety_wit_17 : count_echoes_safety_wit_17.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_echoes_safety_wit_17_split_goal_1.
  - Goal_apply proof_of_count_echoes_safety_wit_17_split_goal_2.
Qed.

Lemma proof_of_count_echoes_safety_wit_22_split_goal_1 : count_echoes_safety_wit_22_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  unfold BirdPowers in PreH20.
  pose proof (PreH20 (i - 1) ltac:(lia)) as [_ [_ [_ [Hps [Hips Hsums]]]]].
  destruct Hsums as [Hlo Hhi].
  rewrite Znth_replace_Znth_Same by lia.
  pose proof (Z.rem_bound_pos (Znth (i - 1) ps 0 * p) 1000000007 ltac:(nia) ltac:(lia)) as Hmod.
  lia.
Qed.

Lemma proof_of_count_echoes_safety_wit_22_split_goal_2 : count_echoes_safety_wit_22_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  unfold BirdPowers in PreH20.
  pose proof (PreH20 (i - 1) ltac:(lia)) as [_ [_ [_ [Hps [Hips Hsums]]]]].
  destruct Hsums as [Hlo Hhi].
  rewrite Znth_replace_Znth_Same by lia.
  pose proof (Z.rem_bound_pos (Znth (i - 1) ps 0 * p) 1000000007 ltac:(nia) ltac:(lia)) as Hmod.
  lia.
Qed.

Lemma proof_of_count_echoes_safety_wit_22 : count_echoes_safety_wit_22.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_echoes_safety_wit_22_split_goal_1.
  - Goal_apply proof_of_count_echoes_safety_wit_22_split_goal_2.
Qed.

Lemma proof_of_count_echoes_safety_wit_40_split_goal_1 : count_echoes_safety_wit_40_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  unfold BirdPowers in PreH16.
  pose proof (PreH16 (length - 1) ltac:(lia)) as [_ [_ [_ [Hps [Hips Hsums]]]]].
  destruct Hips as [Hlo Hhi].
  lia.
Qed.

Lemma proof_of_count_echoes_safety_wit_40_split_goal_2 : count_echoes_safety_wit_40_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  unfold BirdPowers in PreH16.
  pose proof (PreH16 (length - 1) ltac:(lia)) as [_ [_ [_ [Hps [Hips Hsums]]]]].
  destruct Hips as [Hlo Hhi].
  lia.
Qed.

Lemma proof_of_count_echoes_safety_wit_40 : count_echoes_safety_wit_40.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_echoes_safety_wit_40_split_goal_1.
  - Goal_apply proof_of_count_echoes_safety_wit_40_split_goal_2.
Qed.

Lemma proof_of_count_echoes_safety_wit_47_split_goal_1 : count_echoes_safety_wit_47_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  destruct PreH26 as [_ [_ [_ [_ [_ Hbounds]]]]].
  pose proof (Hbounds (last - 1) ltac:(lia)) as [Hfs Hgs_unused].
  nia.
Qed.

Lemma proof_of_count_echoes_safety_wit_47_split_goal_2 : count_echoes_safety_wit_47_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  destruct PreH26 as [_ [_ [_ [_ [_ Hbounds]]]]].
  pose proof (Hbounds (last - 1) ltac:(lia)) as [Hfs Hgs_unused].
  nia.
Qed.

Lemma proof_of_count_echoes_safety_wit_47 : count_echoes_safety_wit_47.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_echoes_safety_wit_47_split_goal_1.
  - Goal_apply proof_of_count_echoes_safety_wit_47_split_goal_2.
Qed.

Lemma proof_of_count_echoes_safety_wit_52_split_goal_1 : count_echoes_safety_wit_52_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  destruct PreH26 as [_ [_ [_ [_ [_ Hbounds]]]]].
  pose proof (Hbounds (last - 1) ltac:(lia)) as [Hfs Hgs_unused].
  pose proof (Hbounds (length - last) ltac:(lia)) as [Hfs_unused Hgs].
  nia.
Qed.

Lemma proof_of_count_echoes_safety_wit_52_split_goal_2 : count_echoes_safety_wit_52_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  destruct PreH26 as [_ [_ [_ [_ [_ Hbounds]]]]].
  pose proof (Hbounds (last - 1) ltac:(lia)) as [Hfs Hgs_unused].
  pose proof (Hbounds (length - last) ltac:(lia)) as [Hfs_unused Hgs].
  nia.
Qed.

Lemma proof_of_count_echoes_safety_wit_52 : count_echoes_safety_wit_52.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_echoes_safety_wit_52_split_goal_1.
  - Goal_apply proof_of_count_echoes_safety_wit_52_split_goal_2.
Qed.

Lemma proof_of_count_echoes_safety_wit_57_split_goal_1 : count_echoes_safety_wit_57_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  destruct PreH26 as [_ [_ [_ [_ [_ Hbounds]]]]].
  pose proof (Hbounds (last - 1) ltac:(lia)) as [Hfs Hgs_unused].
  pose proof (Hbounds length ltac:(lia)) as [Hcurrent Hcurrent_unused].
  assert (Hnonneg : 0 <= Znth (last - 1) fs 0 * left_choices) by nia.
  pose proof (Z.rem_bound_pos (Znth (last - 1) fs 0 * left_choices) 1000000007 Hnonneg ltac:(lia)) as Hrem.
  lia.
Qed.

Lemma proof_of_count_echoes_safety_wit_57_split_goal_2 : count_echoes_safety_wit_57_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  destruct PreH26 as [_ [_ [_ [_ [_ Hbounds]]]]].
  pose proof (Hbounds (last - 1) ltac:(lia)) as [Hfs Hgs_unused].
  pose proof (Hbounds length ltac:(lia)) as [Hcurrent Hcurrent_unused].
  assert (Hnonneg : 0 <= Znth (last - 1) fs 0 * left_choices) by nia.
  pose proof (Z.rem_bound_pos (Znth (last - 1) fs 0 * left_choices) 1000000007 Hnonneg ltac:(lia)) as Hrem.
  lia.
Qed.

Lemma proof_of_count_echoes_safety_wit_57 : count_echoes_safety_wit_57.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_echoes_safety_wit_57_split_goal_1.
  - Goal_apply proof_of_count_echoes_safety_wit_57_split_goal_2.
Qed.

Lemma proof_of_count_echoes_safety_wit_60_split_goal_1 : count_echoes_safety_wit_60_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  destruct PreH26 as [_ [_ [_ [_ [_ Hbounds]]]]].
  pose proof (Hbounds (last - 1) ltac:(lia)) as [Hfs Hgs_unused].
  pose proof (Hbounds (length - last) ltac:(lia)) as [Hfs_unused Hgs].
  pose proof (Hbounds length ltac:(lia)) as [Hcurrent Hcurrent_unused].
  assert (Hnonneg : 0 <= Znth (last - 1) fs 0 * Znth (length - last) gs 0) by nia.
  pose proof (Z.rem_bound_pos (Znth (last - 1) fs 0 * Znth (length - last) gs 0) 1000000007 Hnonneg ltac:(lia)) as Hrem.
  lia.
Qed.

Lemma proof_of_count_echoes_safety_wit_60_split_goal_2 : count_echoes_safety_wit_60_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  destruct PreH26 as [_ [_ [_ [_ [_ Hbounds]]]]].
  pose proof (Hbounds (last - 1) ltac:(lia)) as [Hfs Hgs_unused].
  pose proof (Hbounds (length - last) ltac:(lia)) as [Hfs_unused Hgs].
  pose proof (Hbounds length ltac:(lia)) as [Hcurrent Hcurrent_unused].
  assert (Hnonneg : 0 <= Znth (last - 1) fs 0 * Znth (length - last) gs 0) by nia.
  pose proof (Z.rem_bound_pos (Znth (last - 1) fs 0 * Znth (length - last) gs 0) 1000000007 Hnonneg ltac:(lia)) as Hrem.
  lia.
Qed.

Lemma proof_of_count_echoes_safety_wit_60 : count_echoes_safety_wit_60.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_echoes_safety_wit_60_split_goal_1.
  - Goal_apply proof_of_count_echoes_safety_wit_60_split_goal_2.
Qed.

Lemma proof_of_count_echoes_safety_wit_63_split_goal_1 : count_echoes_safety_wit_63_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | HP : BirdPowers ?p ?upto ?ps ?ips ?sums |- _ =>
      pose proof (HP length ltac:(lia)) as Hlength;
      pose proof (HP (last-1) ltac:(lia)) as Hlast
  end.
  destruct Hlength as [_ [_ [_ [_ [_ Hlength]]]]].
  destruct Hlast as [_ [_ [_ [_ [_ Hlast]]]]].
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_count_echoes_safety_wit_63_split_goal_2 : count_echoes_safety_wit_63_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | HP : BirdPowers ?p ?upto ?ps ?ips ?sums |- _ =>
      pose proof (HP length ltac:(lia)) as Hlength;
      pose proof (HP (last-1) ltac:(lia)) as Hlast
  end.
  destruct Hlength as [_ [_ [_ [_ [_ Hlength]]]]].
  destruct Hlast as [_ [_ [_ [_ [_ Hlast]]]]].
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_count_echoes_safety_wit_63 : count_echoes_safety_wit_63.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_echoes_safety_wit_63_split_goal_1.
  - Goal_apply proof_of_count_echoes_safety_wit_63_split_goal_2.
Qed.

Lemma proof_of_count_echoes_safety_wit_64_split_goal_1 : count_echoes_safety_wit_64_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | HP : BirdPowers ?p ?upto ?ps ?ips ?sums |- _ =>
      pose proof (HP length ltac:(lia)) as Hlength;
      pose proof (HP (last-1) ltac:(lia)) as Hlast
  end.
  destruct Hlength as [_ [_ [_ [_ [_ Hlength]]]]].
  destruct Hlast as [_ [_ [_ [_ [_ Hlast]]]]].
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_count_echoes_safety_wit_64_split_goal_2 : count_echoes_safety_wit_64_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | HP : BirdPowers ?p ?upto ?ps ?ips ?sums |- _ =>
      pose proof (HP length ltac:(lia)) as Hlength;
      pose proof (HP (last-1) ltac:(lia)) as Hlast
  end.
  destruct Hlength as [_ [_ [_ [_ [_ Hlength]]]]].
  destruct Hlast as [_ [_ [_ [_ [_ Hlast]]]]].
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_count_echoes_safety_wit_64 : count_echoes_safety_wit_64.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_echoes_safety_wit_64_split_goal_1.
  - Goal_apply proof_of_count_echoes_safety_wit_64_split_goal_2.
Qed.

Lemma proof_of_count_echoes_safety_wit_70_split_goal_1 : count_echoes_safety_wit_70_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | HP : BirdPowers ?p ?upto ?ps ?ips ?sums |- _ =>
      pose proof (HP length ltac:(lia)) as Hlength;
      pose proof (HP (last-1) ltac:(lia)) as Hlast
  end.
  destruct Hlength as [_ [_ [_ [_ [_ Hlength]]]]].
  destruct Hlast as [_ [_ [_ [_ [_ Hlast]]]]].
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_count_echoes_safety_wit_70_split_goal_2 : count_echoes_safety_wit_70_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | HP : BirdPowers ?p ?upto ?ps ?ips ?sums |- _ =>
      pose proof (HP length ltac:(lia)) as Hlength;
      pose proof (HP (last-1) ltac:(lia)) as Hlast
  end.
  destruct Hlength as [_ [_ [_ [_ [_ Hlength]]]]].
  destruct Hlast as [_ [_ [_ [_ [_ Hlast]]]]].
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_count_echoes_safety_wit_70 : count_echoes_safety_wit_70.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_echoes_safety_wit_70_split_goal_1.
  - Goal_apply proof_of_count_echoes_safety_wit_70_split_goal_2.
Qed.

Lemma proof_of_count_echoes_safety_wit_71_split_goal_1 : count_echoes_safety_wit_71_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | HP : BirdPowers ?p ?upto ?ps ?ips ?sums |- _ =>
      pose proof (HP length ltac:(lia)) as Hlength;
      pose proof (HP (last-1) ltac:(lia)) as Hlast
  end.
  destruct Hlength as [_ [_ [_ [_ [_ Hlength]]]]].
  destruct Hlast as [_ [_ [_ [_ [_ Hlast]]]]].
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_count_echoes_safety_wit_71_split_goal_2 : count_echoes_safety_wit_71_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | HP : BirdPowers ?p ?upto ?ps ?ips ?sums |- _ =>
      pose proof (HP length ltac:(lia)) as Hlength;
      pose proof (HP (last-1) ltac:(lia)) as Hlast
  end.
  destruct Hlength as [_ [_ [_ [_ [_ Hlength]]]]].
  destruct Hlast as [_ [_ [_ [_ [_ Hlast]]]]].
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_count_echoes_safety_wit_71 : count_echoes_safety_wit_71.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_echoes_safety_wit_71_split_goal_1.
  - Goal_apply proof_of_count_echoes_safety_wit_71_split_goal_2.
Qed.

Lemma proof_of_count_echoes_safety_wit_77_split_goal_1 : count_echoes_safety_wit_77_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  destruct PreH26 as (_ & _ & _ & _ & _ & Hrange).
  pose proof (Hrange (last-1) ltac:(lia)) as [Hf _].
  pose proof (Hrange length ltac:(lia)) as [_ Hg].
  pose proof (PreH17 length ltac:(lia)) as (_ & _ & _ & _ & _ & Hs).
  pose proof (PreH17 (last-1) ltac:(lia)) as (_ & _ & _ & _ & _ & Ht).
  pose proof (bird_weighted_bounds__weighted_safety
    (Znth (last-1) fs 0) left_choices
    (Znth length sums 0) (Znth (last-1) sums 0) (Znth length gs 0)
    Hf ltac:(lia) Hs Ht Hg) as Hbounds.
  cbv zeta in Hbounds.
  lia.
Qed.

Lemma proof_of_count_echoes_safety_wit_77_split_goal_2 : count_echoes_safety_wit_77_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  destruct PreH26 as (_ & _ & _ & _ & _ & Hrange).
  pose proof (Hrange (last-1) ltac:(lia)) as [Hf _].
  pose proof (Hrange length ltac:(lia)) as [_ Hg].
  pose proof (PreH17 length ltac:(lia)) as (_ & _ & _ & _ & _ & Hs).
  pose proof (PreH17 (last-1) ltac:(lia)) as (_ & _ & _ & _ & _ & Ht).
  pose proof (bird_weighted_bounds__weighted_safety
    (Znth (last-1) fs 0) left_choices
    (Znth length sums 0) (Znth (last-1) sums 0) (Znth length gs 0)
    Hf ltac:(lia) Hs Ht Hg) as Hbounds.
  cbv zeta in Hbounds.
  lia.
Qed.

Lemma proof_of_count_echoes_safety_wit_77 : count_echoes_safety_wit_77.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_echoes_safety_wit_77_split_goal_1.
  - Goal_apply proof_of_count_echoes_safety_wit_77_split_goal_2.
Qed.

Lemma proof_of_count_echoes_safety_wit_78_split_goal_1 : count_echoes_safety_wit_78_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  destruct PreH26 as (_ & _ & _ & _ & _ & Hrange).
  pose proof (Hrange (last-1) ltac:(lia)) as [Hf _].
  pose proof (Hrange length ltac:(lia)) as [_ Hg].
  pose proof (PreH17 length ltac:(lia)) as (_ & _ & _ & _ & _ & Hs).
  pose proof (PreH17 (last-1) ltac:(lia)) as (_ & _ & _ & _ & _ & Ht).
  pose proof (bird_weighted_bounds__weighted_safety
    (Znth (last-1) fs 0) left_choices
    (Znth length sums 0) (Znth (last-1) sums 0) (Znth length gs 0)
    Hf ltac:(lia) Hs Ht Hg) as Hbounds.
  cbv zeta in Hbounds.
  lia.
Qed.

Lemma proof_of_count_echoes_safety_wit_78_split_goal_2 : count_echoes_safety_wit_78_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  destruct PreH26 as (_ & _ & _ & _ & _ & Hrange).
  pose proof (Hrange (last-1) ltac:(lia)) as [Hf _].
  pose proof (Hrange length ltac:(lia)) as [_ Hg].
  pose proof (PreH17 length ltac:(lia)) as (_ & _ & _ & _ & _ & Hs).
  pose proof (PreH17 (last-1) ltac:(lia)) as (_ & _ & _ & _ & _ & Ht).
  pose proof (bird_weighted_bounds__weighted_safety
    (Znth (last-1) fs 0) left_choices
    (Znth length sums 0) (Znth (last-1) sums 0) (Znth length gs 0)
    Hf ltac:(lia) Hs Ht Hg) as Hbounds.
  cbv zeta in Hbounds.
  lia.
Qed.

Lemma proof_of_count_echoes_safety_wit_78 : count_echoes_safety_wit_78.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_echoes_safety_wit_78_split_goal_1.
  - Goal_apply proof_of_count_echoes_safety_wit_78_split_goal_2.
Qed.

Lemma proof_of_count_echoes_safety_wit_81_split_goal_1 : count_echoes_safety_wit_81_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  destruct PreH26 as (_ & _ & _ & _ & _ & Hrange).
  pose proof (Hrange (last-1) ltac:(lia)) as [Hf _].
  pose proof (Hrange length ltac:(lia)) as [_ Hg].
  pose proof (PreH17 length ltac:(lia)) as (_ & _ & _ & _ & _ & Hs).
  pose proof (PreH17 (last-1) ltac:(lia)) as (_ & _ & _ & _ & _ & Ht).
  pose proof (Hrange (length-last) ltac:(lia)) as [_ Hy].
  pose proof (bird_weighted_bounds__weighted_safety
    (Znth (last-1) fs 0) (Znth (length-last) gs 0)
    (Znth length sums 0) (Znth (last-1) sums 0) (Znth length gs 0)
    Hf ltac:(lia) Hs Ht Hg) as Hbounds.
  cbv zeta in Hbounds.
  lia.
Qed.

Lemma proof_of_count_echoes_safety_wit_81_split_goal_2 : count_echoes_safety_wit_81_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  destruct PreH26 as (_ & _ & _ & _ & _ & Hrange).
  pose proof (Hrange (last-1) ltac:(lia)) as [Hf _].
  pose proof (Hrange length ltac:(lia)) as [_ Hg].
  pose proof (PreH17 length ltac:(lia)) as (_ & _ & _ & _ & _ & Hs).
  pose proof (PreH17 (last-1) ltac:(lia)) as (_ & _ & _ & _ & _ & Ht).
  pose proof (Hrange (length-last) ltac:(lia)) as [_ Hy].
  pose proof (bird_weighted_bounds__weighted_safety
    (Znth (last-1) fs 0) (Znth (length-last) gs 0)
    (Znth length sums 0) (Znth (last-1) sums 0) (Znth length gs 0)
    Hf ltac:(lia) Hs Ht Hg) as Hbounds.
  cbv zeta in Hbounds.
  lia.
Qed.

Lemma proof_of_count_echoes_safety_wit_81 : count_echoes_safety_wit_81.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_echoes_safety_wit_81_split_goal_1.
  - Goal_apply proof_of_count_echoes_safety_wit_81_split_goal_2.
Qed.

Lemma proof_of_count_echoes_safety_wit_82_split_goal_1 : count_echoes_safety_wit_82_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  destruct PreH26 as (_ & _ & _ & _ & _ & Hrange).
  pose proof (Hrange (last-1) ltac:(lia)) as [Hf _].
  pose proof (Hrange length ltac:(lia)) as [_ Hg].
  pose proof (PreH17 length ltac:(lia)) as (_ & _ & _ & _ & _ & Hs).
  pose proof (PreH17 (last-1) ltac:(lia)) as (_ & _ & _ & _ & _ & Ht).
  pose proof (Hrange (length-last) ltac:(lia)) as [_ Hy].
  pose proof (bird_weighted_bounds__weighted_safety
    (Znth (last-1) fs 0) (Znth (length-last) gs 0)
    (Znth length sums 0) (Znth (last-1) sums 0) (Znth length gs 0)
    Hf ltac:(lia) Hs Ht Hg) as Hbounds.
  cbv zeta in Hbounds.
  lia.
Qed.

Lemma proof_of_count_echoes_safety_wit_82_split_goal_2 : count_echoes_safety_wit_82_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  destruct PreH26 as (_ & _ & _ & _ & _ & Hrange).
  pose proof (Hrange (last-1) ltac:(lia)) as [Hf _].
  pose proof (Hrange length ltac:(lia)) as [_ Hg].
  pose proof (PreH17 length ltac:(lia)) as (_ & _ & _ & _ & _ & Hs).
  pose proof (PreH17 (last-1) ltac:(lia)) as (_ & _ & _ & _ & _ & Ht).
  pose proof (Hrange (length-last) ltac:(lia)) as [_ Hy].
  pose proof (bird_weighted_bounds__weighted_safety
    (Znth (last-1) fs 0) (Znth (length-last) gs 0)
    (Znth length sums 0) (Znth (last-1) sums 0) (Znth length gs 0)
    Hf ltac:(lia) Hs Ht Hg) as Hbounds.
  cbv zeta in Hbounds.
  lia.
Qed.

Lemma proof_of_count_echoes_safety_wit_82 : count_echoes_safety_wit_82.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_echoes_safety_wit_82_split_goal_1.
  - Goal_apply proof_of_count_echoes_safety_wit_82_split_goal_2.
Qed.

Lemma proof_of_count_echoes_safety_wit_104_split_goal_1 : count_echoes_safety_wit_104_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | H : BirdWallTable _ _ _ _ _ _ |- _ =>
    destruct H as [_ [_ [_ [_ Hwall]]]]
  end.
  match goal with
  | H : BirdCompleteTable _ _ _ _ _ _ |- _ =>
    destruct H as [_ [_ [_ [_ [_ Hcomplete]]]]]
  end.
  pose proof (Hwall i ltac:(lia)) as Hi.
  pose proof (Hwall j ltac:(lia)) as Hj.
  pose proof (Hcomplete (i-j-1) ltac:(lia)) as [Hf Hg].
  destruct Hi as [Hi0 Hi1].
  destruct Hj as [Hj0 Hj1].
  destruct Hf as [Hf0 Hf1].
  try unfold INT64_MAX, INT64_MIN.
  nia.
Qed.

Lemma proof_of_count_echoes_safety_wit_104_split_goal_2 : count_echoes_safety_wit_104_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | H : BirdWallTable _ _ _ _ _ _ |- _ =>
    destruct H as [_ [_ [_ [_ Hwall]]]]
  end.
  match goal with
  | H : BirdCompleteTable _ _ _ _ _ _ |- _ =>
    destruct H as [_ [_ [_ [_ [_ Hcomplete]]]]]
  end.
  pose proof (Hwall i ltac:(lia)) as Hi.
  pose proof (Hwall j ltac:(lia)) as Hj.
  pose proof (Hcomplete (i-j-1) ltac:(lia)) as [Hf Hg].
  destruct Hi as [Hi0 Hi1].
  destruct Hj as [Hj0 Hj1].
  destruct Hf as [Hf0 Hf1].
  try unfold INT64_MAX, INT64_MIN.
  nia.
Qed.

Lemma proof_of_count_echoes_safety_wit_104 : count_echoes_safety_wit_104.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_echoes_safety_wit_104_split_goal_1.
  - Goal_apply proof_of_count_echoes_safety_wit_104_split_goal_2.
Qed.

Lemma proof_of_count_echoes_safety_wit_105_split_goal_1 : count_echoes_safety_wit_105_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | H : BirdWallTable _ _ _ _ _ _ |- _ =>
    destruct H as [_ [_ [_ [_ Hwall]]]]
  end.
  match goal with
  | H : BirdCompleteTable _ _ _ _ _ _ |- _ =>
    destruct H as [_ [_ [_ [_ [_ Hcomplete]]]]]
  end.
  pose proof (Hwall i ltac:(lia)) as Hi.
  pose proof (Hwall j ltac:(lia)) as Hj.
  pose proof (Hcomplete (i-j-1) ltac:(lia)) as [Hf Hg].
  destruct Hi as [Hi0 Hi1].
  destruct Hj as [Hj0 Hj1].
  destruct Hf as [Hf0 Hf1].
  try unfold INT64_MAX, INT64_MIN.
  nia.
Qed.

Lemma proof_of_count_echoes_safety_wit_105_split_goal_2 : count_echoes_safety_wit_105_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | H : BirdWallTable _ _ _ _ _ _ |- _ =>
    destruct H as [_ [_ [_ [_ Hwall]]]]
  end.
  match goal with
  | H : BirdCompleteTable _ _ _ _ _ _ |- _ =>
    destruct H as [_ [_ [_ [_ [_ Hcomplete]]]]]
  end.
  pose proof (Hwall i ltac:(lia)) as Hi.
  pose proof (Hwall j ltac:(lia)) as Hj.
  pose proof (Hcomplete (i-j-1) ltac:(lia)) as [Hf Hg].
  destruct Hi as [Hi0 Hi1].
  destruct Hj as [Hj0 Hj1].
  destruct Hf as [Hf0 Hf1].
  try unfold INT64_MAX, INT64_MIN.
  nia.
Qed.

Lemma proof_of_count_echoes_safety_wit_105 : count_echoes_safety_wit_105.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_echoes_safety_wit_105_split_goal_1.
  - Goal_apply proof_of_count_echoes_safety_wit_105_split_goal_2.
Qed.

Lemma proof_of_count_echoes_safety_wit_111_split_goal_1 : count_echoes_safety_wit_111_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | H : BirdWallTable _ _ _ _ _ _ |- _ =>
    destruct H as [_ [_ [_ [_ Hwall]]]]
  end.
  match goal with
  | H : BirdCompleteTable _ _ _ _ _ _ |- _ =>
    destruct H as [_ [_ [_ [_ [_ Hcomplete]]]]]
  end.
  pose proof (Hwall i ltac:(lia)) as Hi.
  pose proof (Hwall j ltac:(lia)) as Hj.
  pose proof (Hcomplete (i-j-1) ltac:(lia)) as [Hf Hg].
  destruct Hi as [Hi0 Hi1].
  destruct Hj as [Hj0 Hj1].
  destruct Hf as [Hf0 Hf1].
  try unfold INT64_MAX, INT64_MIN.
  nia.
Qed.

Lemma proof_of_count_echoes_safety_wit_111_split_goal_2 : count_echoes_safety_wit_111_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | H : BirdWallTable _ _ _ _ _ _ |- _ =>
    destruct H as [_ [_ [_ [_ Hwall]]]]
  end.
  match goal with
  | H : BirdCompleteTable _ _ _ _ _ _ |- _ =>
    destruct H as [_ [_ [_ [_ [_ Hcomplete]]]]]
  end.
  pose proof (Hwall i ltac:(lia)) as Hi.
  pose proof (Hwall j ltac:(lia)) as Hj.
  pose proof (Hcomplete (i-j-1) ltac:(lia)) as [Hf Hg].
  destruct Hi as [Hi0 Hi1].
  destruct Hj as [Hj0 Hj1].
  destruct Hf as [Hf0 Hf1].
  try unfold INT64_MAX, INT64_MIN.
  nia.
Qed.

Lemma proof_of_count_echoes_safety_wit_111 : count_echoes_safety_wit_111.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_echoes_safety_wit_111_split_goal_1.
  - Goal_apply proof_of_count_echoes_safety_wit_111_split_goal_2.
Qed.

Lemma proof_of_count_echoes_safety_wit_112_split_goal_1 : count_echoes_safety_wit_112_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | H : BirdWallTable _ _ _ _ _ _ |- _ =>
    destruct H as [_ [_ [_ [_ Hwall]]]]
  end.
  match goal with
  | H : BirdCompleteTable _ _ _ _ _ _ |- _ =>
    destruct H as [_ [_ [_ [_ [_ Hcomplete]]]]]
  end.
  pose proof (Hwall i ltac:(lia)) as Hi.
  pose proof (Hwall j ltac:(lia)) as Hj.
  pose proof (Hcomplete (i-j-1) ltac:(lia)) as [Hf Hg].
  destruct Hi as [Hi0 Hi1].
  destruct Hj as [Hj0 Hj1].
  destruct Hf as [Hf0 Hf1].
  try unfold INT64_MAX, INT64_MIN.
  nia.
Qed.

Lemma proof_of_count_echoes_safety_wit_112_split_goal_2 : count_echoes_safety_wit_112_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | H : BirdWallTable _ _ _ _ _ _ |- _ =>
    destruct H as [_ [_ [_ [_ Hwall]]]]
  end.
  match goal with
  | H : BirdCompleteTable _ _ _ _ _ _ |- _ =>
    destruct H as [_ [_ [_ [_ [_ Hcomplete]]]]]
  end.
  pose proof (Hwall i ltac:(lia)) as Hi.
  pose proof (Hwall j ltac:(lia)) as Hj.
  pose proof (Hcomplete (i-j-1) ltac:(lia)) as [Hf Hg].
  destruct Hi as [Hi0 Hi1].
  destruct Hj as [Hj0 Hj1].
  destruct Hf as [Hf0 Hf1].
  try unfold INT64_MAX, INT64_MIN.
  nia.
Qed.

Lemma proof_of_count_echoes_safety_wit_112 : count_echoes_safety_wit_112.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_echoes_safety_wit_112_split_goal_1.
  - Goal_apply proof_of_count_echoes_safety_wit_112_split_goal_2.
Qed.

Lemma proof_of_count_echoes_safety_wit_118_split_goal_1 : count_echoes_safety_wit_118_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | H : BirdWallTable _ _ _ _ _ _ |- _ =>
    destruct H as [_ [_ [_ [_ Hwall]]]]
  end.
  match goal with
  | H : BirdCompleteTable _ _ _ _ _ _ |- _ =>
    destruct H as [_ [_ [_ [_ [_ Hcomplete]]]]]
  end.
  pose proof (Hwall i ltac:(lia)) as Hi.
  pose proof (Hwall j ltac:(lia)) as Hj.
  pose proof (Hcomplete (i-j-1) ltac:(lia)) as [Hf Hg].
  destruct Hi as [Hi0 Hi1].
  destruct Hj as [Hj0 Hj1].
  destruct Hf as [Hf0 Hf1].
  try unfold INT64_MAX, INT64_MIN.
  nia.
Qed.

Lemma proof_of_count_echoes_safety_wit_118_split_goal_2 : count_echoes_safety_wit_118_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | H : BirdWallTable _ _ _ _ _ _ |- _ =>
    destruct H as [_ [_ [_ [_ Hwall]]]]
  end.
  match goal with
  | H : BirdCompleteTable _ _ _ _ _ _ |- _ =>
    destruct H as [_ [_ [_ [_ [_ Hcomplete]]]]]
  end.
  pose proof (Hwall i ltac:(lia)) as Hi.
  pose proof (Hwall j ltac:(lia)) as Hj.
  pose proof (Hcomplete (i-j-1) ltac:(lia)) as [Hf Hg].
  destruct Hi as [Hi0 Hi1].
  destruct Hj as [Hj0 Hj1].
  destruct Hf as [Hf0 Hf1].
  try unfold INT64_MAX, INT64_MIN.
  nia.
Qed.

Lemma proof_of_count_echoes_safety_wit_118 : count_echoes_safety_wit_118.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_echoes_safety_wit_118_split_goal_1.
  - Goal_apply proof_of_count_echoes_safety_wit_118_split_goal_2.
Qed.

Lemma proof_of_count_echoes_safety_wit_119_split_goal_1 : count_echoes_safety_wit_119_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | H : BirdWallTable _ _ _ _ _ _ |- _ =>
    destruct H as [_ [_ [_ [_ Hwall]]]]
  end.
  match goal with
  | H : BirdCompleteTable _ _ _ _ _ _ |- _ =>
    destruct H as [_ [_ [_ [_ [_ Hcomplete]]]]]
  end.
  pose proof (Hwall i ltac:(lia)) as Hi.
  pose proof (Hwall j ltac:(lia)) as Hj.
  pose proof (Hcomplete (i-j-1) ltac:(lia)) as [Hf Hg].
  destruct Hi as [Hi0 Hi1].
  destruct Hj as [Hj0 Hj1].
  destruct Hf as [Hf0 Hf1].
  try unfold INT64_MAX, INT64_MIN.
  nia.
Qed.

Lemma proof_of_count_echoes_safety_wit_119_split_goal_2 : count_echoes_safety_wit_119_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | H : BirdWallTable _ _ _ _ _ _ |- _ =>
    destruct H as [_ [_ [_ [_ Hwall]]]]
  end.
  match goal with
  | H : BirdCompleteTable _ _ _ _ _ _ |- _ =>
    destruct H as [_ [_ [_ [_ [_ Hcomplete]]]]]
  end.
  pose proof (Hwall i ltac:(lia)) as Hi.
  pose proof (Hwall j ltac:(lia)) as Hj.
  pose proof (Hcomplete (i-j-1) ltac:(lia)) as [Hf Hg].
  destruct Hi as [Hi0 Hi1].
  destruct Hj as [Hj0 Hj1].
  destruct Hf as [Hf0 Hf1].
  try unfold INT64_MAX, INT64_MIN.
  nia.
Qed.

Lemma proof_of_count_echoes_safety_wit_119 : count_echoes_safety_wit_119.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_echoes_safety_wit_119_split_goal_1.
  - Goal_apply proof_of_count_echoes_safety_wit_119_split_goal_2.
Qed.

Lemma proof_of_count_echoes_safety_wit_125_split_goal_1 : count_echoes_safety_wit_125_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  match goal with
  | HW : BirdWallTable ?a ?n ?p ?i ?j ?ws,
    HF : BirdCompleteTable ?p ?n ?r ?q ?fs ?gs |- _ =>
      destruct HW as [_ [_ [_ [_ Hwrange]]]];
      destruct HF as [_ [_ [_ [_ [_ Hfrange]]]]];
      pose proof (Hwrange i ltac:(lia)) as Hwi;
      pose proof (Hwrange j ltac:(lia)) as Hwj;
      pose proof (proj1 (Hfrange (i-j-1) ltac:(lia))) as Hf
  end.
  nia.
Qed.

Lemma proof_of_count_echoes_safety_wit_125_split_goal_2 : count_echoes_safety_wit_125_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  match goal with
  | HW : BirdWallTable ?a ?n ?p ?i ?j ?ws,
    HF : BirdCompleteTable ?p ?n ?r ?q ?fs ?gs |- _ =>
      destruct HW as [_ [_ [_ [_ Hwrange]]]];
      destruct HF as [_ [_ [_ [_ [_ Hfrange]]]]];
      pose proof (Hwrange i ltac:(lia)) as Hwi;
      pose proof (Hwrange j ltac:(lia)) as Hwj;
      pose proof (proj1 (Hfrange (i-j-1) ltac:(lia))) as Hf
  end.
  nia.
Qed.

Lemma proof_of_count_echoes_safety_wit_125 : count_echoes_safety_wit_125.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_echoes_safety_wit_125_split_goal_1.
  - Goal_apply proof_of_count_echoes_safety_wit_125_split_goal_2.
Qed.

Lemma proof_of_count_echoes_safety_wit_126_split_goal_1 : count_echoes_safety_wit_126_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  match goal with
  | HW : BirdWallTable ?a ?n ?p ?i ?j ?ws,
    HF : BirdCompleteTable ?p ?n ?r ?q ?fs ?gs |- _ =>
      destruct HW as [_ [_ [_ [_ Hwrange]]]];
      destruct HF as [_ [_ [_ [_ [_ Hfrange]]]]];
      pose proof (Hwrange i ltac:(lia)) as Hwi;
      pose proof (Hwrange j ltac:(lia)) as Hwj;
      pose proof (proj1 (Hfrange (i-j-1) ltac:(lia))) as Hf
  end.
  nia.
Qed.

Lemma proof_of_count_echoes_safety_wit_126_split_goal_2 : count_echoes_safety_wit_126_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  match goal with
  | HW : BirdWallTable ?a ?n ?p ?i ?j ?ws,
    HF : BirdCompleteTable ?p ?n ?r ?q ?fs ?gs |- _ =>
      destruct HW as [_ [_ [_ [_ Hwrange]]]];
      destruct HF as [_ [_ [_ [_ [_ Hfrange]]]]];
      pose proof (Hwrange i ltac:(lia)) as Hwi;
      pose proof (Hwrange j ltac:(lia)) as Hwj;
      pose proof (proj1 (Hfrange (i-j-1) ltac:(lia))) as Hf
  end.
  nia.
Qed.

Lemma proof_of_count_echoes_safety_wit_126 : count_echoes_safety_wit_126.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_echoes_safety_wit_126_split_goal_1.
  - Goal_apply proof_of_count_echoes_safety_wit_126_split_goal_2.
Qed.

Lemma proof_of_count_echoes_safety_wit_132_split_goal_1 : count_echoes_safety_wit_132_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  match goal with
  | HW : BirdWallTable ?a ?n ?p ?i ?j ?ws,
    HF : BirdCompleteTable ?p ?n ?r ?q ?fs ?gs |- _ =>
      destruct HW as [_ [_ [_ [_ Hwrange]]]];
      destruct HF as [_ [_ [_ [_ [_ Hfrange]]]]];
      pose proof (Hwrange i ltac:(lia)) as Hwi;
      pose proof (Hwrange j ltac:(lia)) as Hwj;
      pose proof (proj1 (Hfrange (i-j-1) ltac:(lia))) as Hf
  end.
  nia.
Qed.

Lemma proof_of_count_echoes_safety_wit_132_split_goal_2 : count_echoes_safety_wit_132_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  match goal with
  | HW : BirdWallTable ?a ?n ?p ?i ?j ?ws,
    HF : BirdCompleteTable ?p ?n ?r ?q ?fs ?gs |- _ =>
      destruct HW as [_ [_ [_ [_ Hwrange]]]];
      destruct HF as [_ [_ [_ [_ [_ Hfrange]]]]];
      pose proof (Hwrange i ltac:(lia)) as Hwi;
      pose proof (Hwrange j ltac:(lia)) as Hwj;
      pose proof (proj1 (Hfrange (i-j-1) ltac:(lia))) as Hf
  end.
  nia.
Qed.

Lemma proof_of_count_echoes_safety_wit_132 : count_echoes_safety_wit_132.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_echoes_safety_wit_132_split_goal_1.
  - Goal_apply proof_of_count_echoes_safety_wit_132_split_goal_2.
Qed.

Lemma proof_of_count_echoes_safety_wit_133_split_goal_1 : count_echoes_safety_wit_133_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  match goal with
  | HW : BirdWallTable ?a ?n ?p ?i ?j ?ws,
    HF : BirdCompleteTable ?p ?n ?r ?q ?fs ?gs |- _ =>
      destruct HW as [_ [_ [_ [_ Hwrange]]]];
      destruct HF as [_ [_ [_ [_ [_ Hfrange]]]]];
      pose proof (Hwrange i ltac:(lia)) as Hwi;
      pose proof (Hwrange j ltac:(lia)) as Hwj;
      pose proof (proj1 (Hfrange (i-j-1) ltac:(lia))) as Hf
  end.
  nia.
Qed.

Lemma proof_of_count_echoes_safety_wit_133_split_goal_2 : count_echoes_safety_wit_133_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  match goal with
  | HW : BirdWallTable ?a ?n ?p ?i ?j ?ws,
    HF : BirdCompleteTable ?p ?n ?r ?q ?fs ?gs |- _ =>
      destruct HW as [_ [_ [_ [_ Hwrange]]]];
      destruct HF as [_ [_ [_ [_ [_ Hfrange]]]]];
      pose proof (Hwrange i ltac:(lia)) as Hwi;
      pose proof (Hwrange j ltac:(lia)) as Hwj;
      pose proof (proj1 (Hfrange (i-j-1) ltac:(lia))) as Hf
  end.
  nia.
Qed.

Lemma proof_of_count_echoes_safety_wit_133 : count_echoes_safety_wit_133.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_echoes_safety_wit_133_split_goal_1.
  - Goal_apply proof_of_count_echoes_safety_wit_133_split_goal_2.
Qed.

Lemma proof_of_count_echoes_safety_wit_139_split_goal_1 : count_echoes_safety_wit_139_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  match goal with
  | H : forall k : Z, 1 <= k <= ?n -> 0 <= Znth k ?a 0 <= ?n |- _ =>
      match goal with
      | Hbad : Znth ?j a 0 >= ?i |- _ =>
          pose proof (H j ltac:(lia)) as Hj; lia
      end
  end.
Qed.

Lemma proof_of_count_echoes_safety_wit_139_split_goal_2 : count_echoes_safety_wit_139_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  match goal with
  | H : forall k : Z, 1 <= k <= ?n -> 0 <= Znth k ?a 0 <= ?n |- _ =>
      match goal with
      | Hbad : Znth ?j a 0 >= ?i |- _ =>
          pose proof (H j ltac:(lia)) as Hj; lia
      end
  end.
Qed.

Lemma proof_of_count_echoes_safety_wit_139 : count_echoes_safety_wit_139.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_echoes_safety_wit_139_split_goal_1.
  - Goal_apply proof_of_count_echoes_safety_wit_139_split_goal_2.
Qed.

Lemma proof_of_count_echoes_safety_wit_140_split_goal_1 : count_echoes_safety_wit_140_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  match goal with
  | H : forall k : Z, 1 <= k <= ?n -> 0 <= Znth k ?a 0 <= ?n |- _ =>
      match goal with
      | Hbad : Znth ?j a 0 >= ?i |- _ =>
          pose proof (H j ltac:(lia)) as Hj; lia
      end
  end.
Qed.

Lemma proof_of_count_echoes_safety_wit_140_split_goal_2 : count_echoes_safety_wit_140_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  match goal with
  | H : forall k : Z, 1 <= k <= ?n -> 0 <= Znth k ?a 0 <= ?n |- _ =>
      match goal with
      | Hbad : Znth ?j a 0 >= ?i |- _ =>
          pose proof (H j ltac:(lia)) as Hj; lia
      end
  end.
Qed.

Lemma proof_of_count_echoes_safety_wit_140 : count_echoes_safety_wit_140.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_echoes_safety_wit_140_split_goal_1.
  - Goal_apply proof_of_count_echoes_safety_wit_140_split_goal_2.
Qed.

Lemma proof_of_count_echoes_safety_wit_146_split_goal_1 : count_echoes_safety_wit_146_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | H : BirdCompleteTable _ _ _ _ _ _ |- _ =>
      unfold BirdCompleteTable in H;
      destruct H as [_ [_ [_ [_ [_ Hcomplete_range]]]]]
  end.
  match goal with
  | H : BirdWallTable _ _ _ _ _ _ |- _ =>
      unfold BirdWallTable in H;
      destruct H as [_ [_ [_ [_ Hwall_range]]]]
  end.
  pose proof (Hcomplete_range (i-j-1) ltac:(lia)) as [Hcomplete Hweighted].
  pose proof (Hwall_range j ltac:(lia)) as Hprevious.
  pose proof (Hwall_range i ltac:(lia)) as Hcurrent.
  dump_pre_spatial.

  nia.
Qed.

Lemma proof_of_count_echoes_safety_wit_146_split_goal_2 : count_echoes_safety_wit_146_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | H : BirdCompleteTable _ _ _ _ _ _ |- _ =>
      unfold BirdCompleteTable in H;
      destruct H as [_ [_ [_ [_ [_ Hcomplete_range]]]]]
  end.
  match goal with
  | H : BirdWallTable _ _ _ _ _ _ |- _ =>
      unfold BirdWallTable in H;
      destruct H as [_ [_ [_ [_ Hwall_range]]]]
  end.
  pose proof (Hcomplete_range (i-j-1) ltac:(lia)) as [Hcomplete Hweighted].
  pose proof (Hwall_range j ltac:(lia)) as Hprevious.
  pose proof (Hwall_range i ltac:(lia)) as Hcurrent.
  dump_pre_spatial.

  nia.
Qed.

Lemma proof_of_count_echoes_safety_wit_146 : count_echoes_safety_wit_146.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_echoes_safety_wit_146_split_goal_1.
  - Goal_apply proof_of_count_echoes_safety_wit_146_split_goal_2.
Qed.

Lemma proof_of_count_echoes_safety_wit_147_split_goal_1 : count_echoes_safety_wit_147_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | H : BirdCompleteTable _ _ _ _ _ _ |- _ =>
      unfold BirdCompleteTable in H;
      destruct H as [_ [_ [_ [_ [_ Hcomplete_range]]]]]
  end.
  match goal with
  | H : BirdWallTable _ _ _ _ _ _ |- _ =>
      unfold BirdWallTable in H;
      destruct H as [_ [_ [_ [_ Hwall_range]]]]
  end.
  pose proof (Hcomplete_range (i-j-1) ltac:(lia)) as [Hcomplete Hweighted].
  pose proof (Hwall_range j ltac:(lia)) as Hprevious.
  pose proof (Hwall_range i ltac:(lia)) as Hcurrent.
  dump_pre_spatial.

  nia.
Qed.

Lemma proof_of_count_echoes_safety_wit_147_split_goal_2 : count_echoes_safety_wit_147_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | H : BirdCompleteTable _ _ _ _ _ _ |- _ =>
      unfold BirdCompleteTable in H;
      destruct H as [_ [_ [_ [_ [_ Hcomplete_range]]]]]
  end.
  match goal with
  | H : BirdWallTable _ _ _ _ _ _ |- _ =>
      unfold BirdWallTable in H;
      destruct H as [_ [_ [_ [_ Hwall_range]]]]
  end.
  pose proof (Hcomplete_range (i-j-1) ltac:(lia)) as [Hcomplete Hweighted].
  pose proof (Hwall_range j ltac:(lia)) as Hprevious.
  pose proof (Hwall_range i ltac:(lia)) as Hcurrent.
  dump_pre_spatial.

  nia.
Qed.

Lemma proof_of_count_echoes_safety_wit_147 : count_echoes_safety_wit_147.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_echoes_safety_wit_147_split_goal_1.
  - Goal_apply proof_of_count_echoes_safety_wit_147_split_goal_2.
Qed.

Lemma proof_of_count_echoes_safety_wit_153_split_goal_1 : count_echoes_safety_wit_153_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | H : BirdCompleteTable _ _ _ _ _ _ |- _ =>
      unfold BirdCompleteTable in H;
      destruct H as [_ [_ [_ [_ [_ Hcomplete_range]]]]]
  end.
  match goal with
  | H : BirdWallTable _ _ _ _ _ _ |- _ =>
      unfold BirdWallTable in H;
      destruct H as [_ [_ [_ [_ Hwall_range]]]]
  end.
  pose proof (Hcomplete_range (i-j-1) ltac:(lia)) as [Hcomplete Hweighted].
  pose proof (Hwall_range j ltac:(lia)) as Hprevious.
  pose proof (Hwall_range i ltac:(lia)) as Hcurrent.
  dump_pre_spatial.

  nia.
Qed.

Lemma proof_of_count_echoes_safety_wit_153_split_goal_2 : count_echoes_safety_wit_153_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | H : BirdCompleteTable _ _ _ _ _ _ |- _ =>
      unfold BirdCompleteTable in H;
      destruct H as [_ [_ [_ [_ [_ Hcomplete_range]]]]]
  end.
  match goal with
  | H : BirdWallTable _ _ _ _ _ _ |- _ =>
      unfold BirdWallTable in H;
      destruct H as [_ [_ [_ [_ Hwall_range]]]]
  end.
  pose proof (Hcomplete_range (i-j-1) ltac:(lia)) as [Hcomplete Hweighted].
  pose proof (Hwall_range j ltac:(lia)) as Hprevious.
  pose proof (Hwall_range i ltac:(lia)) as Hcurrent.
  dump_pre_spatial.

  nia.
Qed.

Lemma proof_of_count_echoes_safety_wit_153 : count_echoes_safety_wit_153.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_echoes_safety_wit_153_split_goal_1.
  - Goal_apply proof_of_count_echoes_safety_wit_153_split_goal_2.
Qed.

Lemma proof_of_count_echoes_safety_wit_154_split_goal_1 : count_echoes_safety_wit_154_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | H : BirdCompleteTable _ _ _ _ _ _ |- _ =>
      unfold BirdCompleteTable in H;
      destruct H as [_ [_ [_ [_ [_ Hcomplete_range]]]]]
  end.
  match goal with
  | H : BirdWallTable _ _ _ _ _ _ |- _ =>
      unfold BirdWallTable in H;
      destruct H as [_ [_ [_ [_ Hwall_range]]]]
  end.
  pose proof (Hcomplete_range (i-j-1) ltac:(lia)) as [Hcomplete Hweighted].
  pose proof (Hwall_range j ltac:(lia)) as Hprevious.
  pose proof (Hwall_range i ltac:(lia)) as Hcurrent.
  dump_pre_spatial.

  nia.
Qed.

Lemma proof_of_count_echoes_safety_wit_154_split_goal_2 : count_echoes_safety_wit_154_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | H : BirdCompleteTable _ _ _ _ _ _ |- _ =>
      unfold BirdCompleteTable in H;
      destruct H as [_ [_ [_ [_ [_ Hcomplete_range]]]]]
  end.
  match goal with
  | H : BirdWallTable _ _ _ _ _ _ |- _ =>
      unfold BirdWallTable in H;
      destruct H as [_ [_ [_ [_ Hwall_range]]]]
  end.
  pose proof (Hcomplete_range (i-j-1) ltac:(lia)) as [Hcomplete Hweighted].
  pose proof (Hwall_range j ltac:(lia)) as Hprevious.
  pose proof (Hwall_range i ltac:(lia)) as Hcurrent.
  dump_pre_spatial.

  nia.
Qed.

Lemma proof_of_count_echoes_safety_wit_154 : count_echoes_safety_wit_154.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_echoes_safety_wit_154_split_goal_1.
  - Goal_apply proof_of_count_echoes_safety_wit_154_split_goal_2.
Qed.

Lemma proof_of_count_echoes_safety_wit_160_split_goal_1 : count_echoes_safety_wit_160_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | H : BirdCompleteTable _ _ _ _ _ _ |- _ =>
      unfold BirdCompleteTable in H;
      destruct H as [_ [_ [_ [_ [_ Hcomplete_range]]]]]
  end.
  match goal with
  | H : BirdWallTable _ _ _ _ _ _ |- _ =>
      unfold BirdWallTable in H;
      destruct H as [_ [_ [_ [_ Hwall_range]]]]
  end.
  pose proof (Hcomplete_range (i-j-1) ltac:(lia)) as [Hcomplete Hweighted].
  pose proof (Hwall_range j ltac:(lia)) as Hprevious.
  pose proof (Hwall_range i ltac:(lia)) as Hcurrent.
  dump_pre_spatial.

  nia.
Qed.

Lemma proof_of_count_echoes_safety_wit_160_split_goal_2 : count_echoes_safety_wit_160_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | H : BirdCompleteTable _ _ _ _ _ _ |- _ =>
      unfold BirdCompleteTable in H;
      destruct H as [_ [_ [_ [_ [_ Hcomplete_range]]]]]
  end.
  match goal with
  | H : BirdWallTable _ _ _ _ _ _ |- _ =>
      unfold BirdWallTable in H;
      destruct H as [_ [_ [_ [_ Hwall_range]]]]
  end.
  pose proof (Hcomplete_range (i-j-1) ltac:(lia)) as [Hcomplete Hweighted].
  pose proof (Hwall_range j ltac:(lia)) as Hprevious.
  pose proof (Hwall_range i ltac:(lia)) as Hcurrent.
  dump_pre_spatial.

  nia.
Qed.

Lemma proof_of_count_echoes_safety_wit_160 : count_echoes_safety_wit_160.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_echoes_safety_wit_160_split_goal_1.
  - Goal_apply proof_of_count_echoes_safety_wit_160_split_goal_2.
Qed.

Lemma proof_of_count_echoes_safety_wit_161_split_goal_1 : count_echoes_safety_wit_161_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | H : BirdCompleteTable _ _ _ _ _ _ |- _ =>
      unfold BirdCompleteTable in H;
      destruct H as [_ [_ [_ [_ [_ Hcomplete_range]]]]]
  end.
  match goal with
  | H : BirdWallTable _ _ _ _ _ _ |- _ =>
      unfold BirdWallTable in H;
      destruct H as [_ [_ [_ [_ Hwall_range]]]]
  end.
  pose proof (Hcomplete_range (i-j-1) ltac:(lia)) as [Hcomplete Hweighted].
  pose proof (Hwall_range j ltac:(lia)) as Hprevious.
  pose proof (Hwall_range i ltac:(lia)) as Hcurrent.
  dump_pre_spatial.

  nia.
Qed.

Lemma proof_of_count_echoes_safety_wit_161_split_goal_2 : count_echoes_safety_wit_161_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | H : BirdCompleteTable _ _ _ _ _ _ |- _ =>
      unfold BirdCompleteTable in H;
      destruct H as [_ [_ [_ [_ [_ Hcomplete_range]]]]]
  end.
  match goal with
  | H : BirdWallTable _ _ _ _ _ _ |- _ =>
      unfold BirdWallTable in H;
      destruct H as [_ [_ [_ [_ Hwall_range]]]]
  end.
  pose proof (Hcomplete_range (i-j-1) ltac:(lia)) as [Hcomplete Hweighted].
  pose proof (Hwall_range j ltac:(lia)) as Hprevious.
  pose proof (Hwall_range i ltac:(lia)) as Hcurrent.
  dump_pre_spatial.

  nia.
Qed.

Lemma proof_of_count_echoes_safety_wit_161 : count_echoes_safety_wit_161.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_echoes_safety_wit_161_split_goal_1.
  - Goal_apply proof_of_count_echoes_safety_wit_161_split_goal_2.
Qed.

Lemma proof_of_count_echoes_safety_wit_192_split_goal_1 : count_echoes_safety_wit_192_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  all: (dump_pre_spatial;
        pose proof (PreH12 i ltac:(lia)); lia).
Qed.

Lemma proof_of_count_echoes_safety_wit_192_split_goal_2 : count_echoes_safety_wit_192_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  all: (dump_pre_spatial;
        pose proof (PreH12 i ltac:(lia)); lia).
Qed.

Lemma proof_of_count_echoes_safety_wit_192 : count_echoes_safety_wit_192.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_echoes_safety_wit_192_split_goal_1.
  - Goal_apply proof_of_count_echoes_safety_wit_192_split_goal_2.
Qed.

Lemma proof_of_count_echoes_safety_wit_196_split_goal_1 : count_echoes_safety_wit_196_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  all: (dump_pre_spatial;
        destruct PreH27 as [_ [_ [_ [_ Hwall]]]];
        specialize (Hwall i ltac:(lia));
        unfold BirdPowers in PreH25;
        specialize (PreH25 difference ltac:(lia));
        destruct PreH25 as [_ [_ [_ [Hpower _]]]];
        nia).
Qed.

Lemma proof_of_count_echoes_safety_wit_196_split_goal_2 : count_echoes_safety_wit_196_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  all: (dump_pre_spatial;
        destruct PreH27 as [_ [_ [_ [_ Hwall]]]];
        specialize (Hwall i ltac:(lia));
        unfold BirdPowers in PreH25;
        specialize (PreH25 difference ltac:(lia));
        destruct PreH25 as [_ [_ [_ [Hpower _]]]];
        nia).
Qed.

Lemma proof_of_count_echoes_safety_wit_196 : count_echoes_safety_wit_196.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_echoes_safety_wit_196_split_goal_1.
  - Goal_apply proof_of_count_echoes_safety_wit_196_split_goal_2.
Qed.

Lemma proof_of_count_echoes_safety_wit_199_split_goal_1 : count_echoes_safety_wit_199_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  all: (dump_pre_spatial;
        destruct PreH27 as [_ [_ [_ [_ Hwall]]]];
        specialize (Hwall i ltac:(lia));
        unfold BirdPowers in PreH25;
        specialize (PreH25 (-difference) ltac:(lia));
        destruct PreH25 as [_ [_ [_ [_ [Hpower _]]]]];
        nia).
Qed.

Lemma proof_of_count_echoes_safety_wit_199_split_goal_2 : count_echoes_safety_wit_199_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  all: (dump_pre_spatial;
        destruct PreH27 as [_ [_ [_ [_ Hwall]]]];
        specialize (Hwall i ltac:(lia));
        unfold BirdPowers in PreH25;
        specialize (PreH25 (-difference) ltac:(lia));
        destruct PreH25 as [_ [_ [_ [_ [Hpower _]]]]];
        nia).
Qed.

Lemma proof_of_count_echoes_safety_wit_199 : count_echoes_safety_wit_199.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_echoes_safety_wit_199_split_goal_1.
  - Goal_apply proof_of_count_echoes_safety_wit_199_split_goal_2.
Qed.

Lemma proof_of_count_echoes_safety_wit_208_split_goal_1 : count_echoes_safety_wit_208_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  all: (dump_pre_spatial;
        destruct PreH26 as [_ [_ [_ [_ Hwall]]]];
        specialize (Hwall (n + 1) ltac:(lia));
        nia).
Qed.

Lemma proof_of_count_echoes_safety_wit_208_split_goal_2 : count_echoes_safety_wit_208_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  all: (dump_pre_spatial;
        destruct PreH26 as [_ [_ [_ [_ Hwall]]]];
        specialize (Hwall (n + 1) ltac:(lia));
        nia).
Qed.

Lemma proof_of_count_echoes_safety_wit_208 : count_echoes_safety_wit_208.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_echoes_safety_wit_208_split_goal_1.
  - Goal_apply proof_of_count_echoes_safety_wit_208_split_goal_2.
Qed.

Lemma proof_of_count_echoes_entail_wit_1_split_goal_1 : count_echoes_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  unfold BirdPowers; intros k Hk; assert (k=0) by lia; subst k.
  repeat rewrite Znth_replace_Znth_Same by lia.
  rewrite bird_choice_empty__inverse_powers.
  unfold BirdPower; cbn; repeat split; reflexivity || lia.
Qed.

Lemma proof_of_count_echoes_entail_wit_1_split_goal_2 : count_echoes_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hprange : 1 <= p <= 1000000006) by lia.
  rewrite Z.rem_mod_nonneg by nia.
  unfold ModularPower in *; subst retval.
  exact (bird_fermat_inverse__inverse_powers p Hprange).
Qed.

Lemma proof_of_count_echoes_entail_wit_1_split_goal_3 : count_echoes_entail_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  all: rewrite Zlength_replace_Znth; assumption.
Qed.

Lemma proof_of_count_echoes_entail_wit_1_split_goal_4 : count_echoes_entail_wit_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia).
  all: rewrite Zlength_replace_Znth; assumption.
Qed.

Lemma proof_of_count_echoes_entail_wit_1_split_goal_5 : count_echoes_entail_wit_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia).
  all: rewrite Zlength_replace_Znth; assumption.
Qed.

Lemma proof_of_count_echoes_entail_wit_1 : count_echoes_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_echoes_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_count_echoes_entail_wit_1_split_goal_2.
  - Goal_apply proof_of_count_echoes_entail_wit_1_split_goal_3.
  - Goal_apply proof_of_count_echoes_entail_wit_1_split_goal_4.
  - Goal_apply proof_of_count_echoes_entail_wit_1_split_goal_5.
Qed.

Lemma proof_of_count_echoes_entail_wit_2_split_goal_1 : count_echoes_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  eapply bird_powers_step__inverse_powers; eauto; lia.
Qed.

Lemma proof_of_count_echoes_entail_wit_2_split_goal_2 : count_echoes_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  all: rewrite Zlength_replace_Znth; assumption.
Qed.

Lemma proof_of_count_echoes_entail_wit_2_split_goal_3 : count_echoes_entail_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  all: rewrite Zlength_replace_Znth; assumption.
Qed.

Lemma proof_of_count_echoes_entail_wit_2_split_goal_4 : count_echoes_entail_wit_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia).
  all: rewrite Zlength_replace_Znth; assumption.
Qed.

Lemma proof_of_count_echoes_entail_wit_2 : count_echoes_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_echoes_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_count_echoes_entail_wit_2_split_goal_2.
  - Goal_apply proof_of_count_echoes_entail_wit_2_split_goal_3.
  - Goal_apply proof_of_count_echoes_entail_wit_2_split_goal_4.
Qed.

Lemma proof_of_count_echoes_entail_wit_3_split_goal_1 : count_echoes_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: lia.
Qed.

Lemma proof_of_count_echoes_entail_wit_3_split_goal_2 : count_echoes_entail_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: replace (n + 1) with i by lia.
  all: assumption.
Qed.

Lemma proof_of_count_echoes_entail_wit_3 : count_echoes_entail_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_echoes_entail_wit_3_split_goal_1.
  - Goal_apply proof_of_count_echoes_entail_wit_3_split_goal_2.
Qed.

Lemma proof_of_count_echoes_entail_wit_4_split_goal_1 : count_echoes_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z.eq_dec k i) as [->|Hki].
  - rewrite !Znth_replace_Znth_Same by lia. split; reflexivity.
  - rewrite !Znth_replace_Znth_Diff by lia. apply PreH19. lia.
Qed.

Lemma proof_of_count_echoes_entail_wit_4_split_goal_2 : count_echoes_entail_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: rewrite Zlength_replace_Znth.
  all: assumption.
Qed.

Lemma proof_of_count_echoes_entail_wit_4_split_goal_3 : count_echoes_entail_wit_4_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: rewrite Zlength_replace_Znth.
  all: assumption.
Qed.

Lemma proof_of_count_echoes_entail_wit_4 : count_echoes_entail_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_echoes_entail_wit_4_split_goal_1.
  - Goal_apply proof_of_count_echoes_entail_wit_4_split_goal_2.
  - Goal_apply proof_of_count_echoes_entail_wit_4_split_goal_3.
Qed.

Lemma proof_of_count_echoes_entail_wit_5_split_goal_1 : count_echoes_entail_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: apply complete_init__initialization; try assumption.
  all: intros k Hk.
  all: apply PreH19.
  all: lia.
Qed.

Lemma proof_of_count_echoes_entail_wit_5_split_goal_2 : count_echoes_entail_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: unfold BirdLeftChoices.
  all: rewrite sum_Z_range_empty by lia.
  all: reflexivity.
Qed.

Lemma proof_of_count_echoes_entail_wit_5_split_goal_3 : count_echoes_entail_wit_5_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: rewrite Zlength_replace_Znth.
  all: assumption.
Qed.

Lemma proof_of_count_echoes_entail_wit_5 : count_echoes_entail_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_echoes_entail_wit_5_split_goal_1.
  - Goal_apply proof_of_count_echoes_entail_wit_5_split_goal_2.
  - Goal_apply proof_of_count_echoes_entail_wit_5_split_goal_3.
Qed.

Lemma proof_of_count_echoes_entail_wit_6_split_goal_1 : count_echoes_entail_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  match goal with H : BirdPowers _ _ _ _ _ |- _ => unfold BirdPowers in H; pose proof (H (length-1) ltac:(lia)) as Hb end.
  destruct Hb as [_ [Ei _]].
  rewrite Ei.
  rewrite Z.rem_mod_nonneg by (pose proof (bird_power_range__inverse_powers p (-(length-1))); lia).
  match goal with H : left_choices = BirdLeftChoices _ _ |- _ => rewrite H end.
  symmetry; apply bird_left_choices_step__inverse_powers; lia.
Qed.

Lemma proof_of_count_echoes_entail_wit_6_split_goal_2 : count_echoes_entail_wit_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  all: pose proof (Z.rem_bound_pos (left_choices + Znth (length-1) ips 0) 1000000007 ltac:(match goal with H : BirdPowers _ _ _ _ _ |- _ => unfold BirdPowers in H; pose proof (H (length-1) ltac:(lia)) as Hb end; lia) ltac:(lia)); lia.
Qed.

Lemma proof_of_count_echoes_entail_wit_6_split_goal_3 : count_echoes_entail_wit_6_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  all: pose proof (Z.rem_bound_pos (left_choices + Znth (length-1) ips 0) 1000000007 ltac:(match goal with H : BirdPowers _ _ _ _ _ |- _ => unfold BirdPowers in H; pose proof (H (length-1) ltac:(lia)) as Hb end; lia) ltac:(lia)); lia.
Qed.

Lemma proof_of_count_echoes_entail_wit_6 : count_echoes_entail_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_echoes_entail_wit_6_split_goal_1.
  - Goal_apply proof_of_count_echoes_entail_wit_6_split_goal_2.
  - Goal_apply proof_of_count_echoes_entail_wit_6_split_goal_3.
Qed.

Lemma proof_of_count_echoes_entail_wit_7_1_split_goal_1 : count_echoes_entail_wit_7_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst last.
  destruct (bird_table_completed__complete_pivots p n length length fs gs
    (length-1) PreH26 ltac:(lia)) as [Hfc Hgc].
  destruct (bird_table_ranges__complete_pivots p n length length fs gs
    (length-1) PreH26 ltac:(lia)) as [[Hfl Hfu] Hgr].
  destruct (bird_choices_from_powers__complete_pivots p n ps ips sums
    length length PreH17 ltac:(lia) ltac:(lia)) as [[Hchoice0 HchoiceM] HchoiceEq].
  eapply bird_complete_table_c_step__complete_pivots; try lia; try eassumption.
  all: try (apply Z.mul_nonneg_nonneg; lia).
  all: rewrite Hfc, PreH25; symmetry;
    apply bird_endpoint_factorization__complete_pivots; lia.
Qed.

Lemma proof_of_count_echoes_entail_wit_7_1_split_goal_2 : count_echoes_entail_wit_7_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Zlength_replace_Znth; assumption.
Qed.

Lemma proof_of_count_echoes_entail_wit_7_1_split_goal_3 : count_echoes_entail_wit_7_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Zlength_replace_Znth; assumption.
Qed.

Lemma proof_of_count_echoes_entail_wit_7_1 : count_echoes_entail_wit_7_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_echoes_entail_wit_7_1_split_goal_1.
  - Goal_apply proof_of_count_echoes_entail_wit_7_1_split_goal_2.
  - Goal_apply proof_of_count_echoes_entail_wit_7_1_split_goal_3.
Qed.

Lemma proof_of_count_echoes_entail_wit_7_2_split_goal_1 : count_echoes_entail_wit_7_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (bird_table_completed__complete_pivots p n length last fs gs
    (last-1) PreH26 ltac:(lia)) as [Hfc Hgc].
  destruct (bird_table_completed__complete_pivots p n length last fs gs
    (length-last) PreH26 ltac:(lia)) as [Hfrc Hgrc].
  destruct (bird_table_ranges__complete_pivots p n length last fs gs
    (last-1) PreH26 ltac:(lia)) as [[Hfl Hfu] Hgl].
  destruct (bird_table_ranges__complete_pivots p n length last fs gs
    (length-last) PreH26 ltac:(lia)) as [Hfr [Hgr0 HgrM]].
  destruct (bird_choices_from_powers__complete_pivots p n ps ips sums
    length last PreH17 ltac:(lia) ltac:(lia)) as [[Hchoice0 HchoiceM] HchoiceEq].
  eapply bird_complete_table_c_step__complete_pivots; try lia; try eassumption.
  all: try (apply Z.mul_nonneg_nonneg; lia).
  all: rewrite Hfc, Hgrc; symmetry;
    apply bird_interior_factorization__complete_pivots; lia.
Qed.

Lemma proof_of_count_echoes_entail_wit_7_2_split_goal_2 : count_echoes_entail_wit_7_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Zlength_replace_Znth; assumption.
Qed.

Lemma proof_of_count_echoes_entail_wit_7_2_split_goal_3 : count_echoes_entail_wit_7_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Zlength_replace_Znth; assumption.
Qed.

Lemma proof_of_count_echoes_entail_wit_7_2 : count_echoes_entail_wit_7_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_echoes_entail_wit_7_2_split_goal_1.
  - Goal_apply proof_of_count_echoes_entail_wit_7_2_split_goal_2.
  - Goal_apply proof_of_count_echoes_entail_wit_7_2_split_goal_3.
Qed.

Lemma proof_of_count_echoes_entail_wit_8_split_goal_1 : count_echoes_entail_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply (bird_complete_table_advance__complete_pivots p n length last fs gs);
    [lia|lia|exact PreH25].
Qed.

Lemma proof_of_count_echoes_entail_wit_8_split_goal_2 : count_echoes_entail_wit_8_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: replace (length + 1 - 1) with length by lia; assumption.
Qed.

Lemma proof_of_count_echoes_entail_wit_8 : count_echoes_entail_wit_8.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_echoes_entail_wit_8_split_goal_1.
  - Goal_apply proof_of_count_echoes_entail_wit_8_split_goal_2.
Qed.

Lemma proof_of_count_echoes_entail_wit_9_split_goal_1 : count_echoes_entail_wit_9_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: lia.
Qed.

Lemma proof_of_count_echoes_entail_wit_9_split_goal_2 : count_echoes_entail_wit_9_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: replace (n + 1) with length by lia.
  all: assumption.
Qed.

Lemma proof_of_count_echoes_entail_wit_9 : count_echoes_entail_wit_9.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_echoes_entail_wit_9_split_goal_1.
  - Goal_apply proof_of_count_echoes_entail_wit_9_split_goal_2.
Qed.

Lemma proof_of_count_echoes_entail_wit_10_split_goal_1 : count_echoes_entail_wit_10_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z.eq_dec k i) as [->|Hki].
  - rewrite Znth_replace_Znth_Same by lia. reflexivity.
  - rewrite Znth_replace_Znth_Diff by lia. apply PreH23. lia.
Qed.

Lemma proof_of_count_echoes_entail_wit_10_split_goal_2 : count_echoes_entail_wit_10_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: rewrite Zlength_replace_Znth.
  all: assumption.
Qed.

Lemma proof_of_count_echoes_entail_wit_10 : count_echoes_entail_wit_10.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_echoes_entail_wit_10_split_goal_1.
  - Goal_apply proof_of_count_echoes_entail_wit_10_split_goal_2.
Qed.

Lemma proof_of_count_echoes_entail_wit_11_split_goal_1 : count_echoes_entail_wit_11_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: apply wall_init__initialization; try assumption.
  all: intros k Hk.
  all: apply PreH23.
  all: lia.
Qed.

Lemma proof_of_count_echoes_entail_wit_11_split_goal_2 : count_echoes_entail_wit_11_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: rewrite Zlength_replace_Znth.
  all: assumption.
Qed.

Lemma proof_of_count_echoes_entail_wit_11 : count_echoes_entail_wit_11.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_echoes_entail_wit_11_split_goal_1.
  - Goal_apply proof_of_count_echoes_entail_wit_11_split_goal_2.
Qed.

Lemma proof_of_count_echoes_entail_wit_13_1_split_goal_1 : count_echoes_entail_wit_13_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try subst j.
  eapply bird_wall_table_crem_update__wall_updates; try eassumption; try lia.
  unfold BirdWallCompatible. split; intuition lia.
Qed.

Lemma proof_of_count_echoes_entail_wit_13_1_split_goal_2 : count_echoes_entail_wit_13_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Zlength_replace_Znth; assumption.
Qed.

Lemma proof_of_count_echoes_entail_wit_13_1 : count_echoes_entail_wit_13_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_echoes_entail_wit_13_1_split_goal_1.
  - Goal_apply proof_of_count_echoes_entail_wit_13_1_split_goal_2.
Qed.

Lemma proof_of_count_echoes_entail_wit_13_2_split_goal_1 : count_echoes_entail_wit_13_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try subst j.
  eapply bird_wall_table_crem_update__wall_updates; try eassumption; try lia.
  unfold BirdWallCompatible. split; intuition lia.
Qed.

Lemma proof_of_count_echoes_entail_wit_13_2_split_goal_2 : count_echoes_entail_wit_13_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Zlength_replace_Znth; assumption.
Qed.

Lemma proof_of_count_echoes_entail_wit_13_2 : count_echoes_entail_wit_13_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_echoes_entail_wit_13_2_split_goal_1.
  - Goal_apply proof_of_count_echoes_entail_wit_13_2_split_goal_2.
Qed.

Lemma proof_of_count_echoes_entail_wit_13_3_split_goal_1 : count_echoes_entail_wit_13_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try subst j.
  eapply bird_wall_table_crem_update__wall_updates; try eassumption; try lia.
  unfold BirdWallCompatible. split; intuition lia.
Qed.

Lemma proof_of_count_echoes_entail_wit_13_3_split_goal_2 : count_echoes_entail_wit_13_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Zlength_replace_Znth; assumption.
Qed.

Lemma proof_of_count_echoes_entail_wit_13_3 : count_echoes_entail_wit_13_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_echoes_entail_wit_13_3_split_goal_1.
  - Goal_apply proof_of_count_echoes_entail_wit_13_3_split_goal_2.
Qed.

Lemma proof_of_count_echoes_entail_wit_13_4_split_goal_1 : count_echoes_entail_wit_13_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try subst j.
  eapply bird_wall_table_crem_update__wall_updates; try eassumption; try lia.
  unfold BirdWallCompatible. split; intuition lia.
Qed.

Lemma proof_of_count_echoes_entail_wit_13_4_split_goal_2 : count_echoes_entail_wit_13_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Zlength_replace_Znth; assumption.
Qed.

Lemma proof_of_count_echoes_entail_wit_13_4 : count_echoes_entail_wit_13_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_echoes_entail_wit_13_4_split_goal_1.
  - Goal_apply proof_of_count_echoes_entail_wit_13_4_split_goal_2.
Qed.

Lemma proof_of_count_echoes_entail_wit_13_5_split_goal_1 : count_echoes_entail_wit_13_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try subst j.
  eapply bird_wall_table_crem_update__wall_updates; try eassumption; try lia.
  unfold BirdWallCompatible. split; intuition lia.
Qed.

Lemma proof_of_count_echoes_entail_wit_13_5_split_goal_2 : count_echoes_entail_wit_13_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Zlength_replace_Znth; assumption.
Qed.

Lemma proof_of_count_echoes_entail_wit_13_5 : count_echoes_entail_wit_13_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_echoes_entail_wit_13_5_split_goal_1.
  - Goal_apply proof_of_count_echoes_entail_wit_13_5_split_goal_2.
Qed.

Lemma proof_of_count_echoes_entail_wit_13_6_split_goal_1 : count_echoes_entail_wit_13_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  exfalso.
  match goal with
  | H : forall k : Z, _ -> _ /\ _ |- _ =>
      let Hb := fresh "Hb" in pose proof (H j ltac:(lia)) as Hb; lia
  end.
Qed.

Lemma proof_of_count_echoes_entail_wit_13_6_split_goal_2 : count_echoes_entail_wit_13_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Zlength_replace_Znth; assumption.
Qed.

Lemma proof_of_count_echoes_entail_wit_13_6 : count_echoes_entail_wit_13_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_echoes_entail_wit_13_6_split_goal_1.
  - Goal_apply proof_of_count_echoes_entail_wit_13_6_split_goal_2.
Qed.

Lemma proof_of_count_echoes_entail_wit_13_7_split_goal_1 : count_echoes_entail_wit_13_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try subst j.
  eapply bird_wall_table_crem_update__wall_updates; try eassumption; try lia.
  unfold BirdWallCompatible. split; intuition lia.
Qed.

Lemma proof_of_count_echoes_entail_wit_13_7_split_goal_2 : count_echoes_entail_wit_13_7_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Zlength_replace_Znth; assumption.
Qed.

Lemma proof_of_count_echoes_entail_wit_13_7 : count_echoes_entail_wit_13_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_echoes_entail_wit_13_7_split_goal_1.
  - Goal_apply proof_of_count_echoes_entail_wit_13_7_split_goal_2.
Qed.

Lemma proof_of_count_echoes_entail_wit_13_8_split_goal_1 : count_echoes_entail_wit_13_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try subst j.
  eapply bird_wall_table_crem_update__wall_updates; try eassumption; try lia.
  unfold BirdWallCompatible. split; intuition lia.
Qed.

Lemma proof_of_count_echoes_entail_wit_13_8_split_goal_2 : count_echoes_entail_wit_13_8_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Zlength_replace_Znth; assumption.
Qed.

Lemma proof_of_count_echoes_entail_wit_13_8 : count_echoes_entail_wit_13_8.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_echoes_entail_wit_13_8_split_goal_1.
  - Goal_apply proof_of_count_echoes_entail_wit_13_8_split_goal_2.
Qed.

Lemma proof_of_count_echoes_entail_wit_13_9_split_goal_1 : count_echoes_entail_wit_13_9_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try subst j.
  eapply bird_wall_table_crem_update__wall_updates; try eassumption; try lia.
  unfold BirdWallCompatible. split; intuition lia.
Qed.

Lemma proof_of_count_echoes_entail_wit_13_9_split_goal_2 : count_echoes_entail_wit_13_9_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Zlength_replace_Znth; assumption.
Qed.

Lemma proof_of_count_echoes_entail_wit_13_9 : count_echoes_entail_wit_13_9.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_echoes_entail_wit_13_9_split_goal_1.
  - Goal_apply proof_of_count_echoes_entail_wit_13_9_split_goal_2.
Qed.

Lemma proof_of_count_echoes_entail_wit_13_10_split_goal_1 : count_echoes_entail_wit_13_10_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || assumption).
  eapply bird_wall_table_skip__wall_control.
  - lia.
  - unfold BirdWallCompatible. intuition lia.
  - eassumption.
Qed.

Lemma proof_of_count_echoes_entail_wit_13_10 : count_echoes_entail_wit_13_10.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_echoes_entail_wit_13_10_split_goal_1.
Qed.

Lemma proof_of_count_echoes_entail_wit_13_11_split_goal_1 : count_echoes_entail_wit_13_11_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || assumption).
  replace (0 + 1) with (j + 1) by lia.
  eapply bird_wall_table_skip__wall_control.
  - lia.
  - unfold BirdWallCompatible. intuition lia.
  - eassumption.
Qed.

Lemma proof_of_count_echoes_entail_wit_13_11 : count_echoes_entail_wit_13_11.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_echoes_entail_wit_13_11_split_goal_1.
Qed.

Lemma proof_of_count_echoes_entail_wit_13_12_split_goal_1 : count_echoes_entail_wit_13_12_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || assumption).
  eapply bird_wall_table_skip__wall_control.
  - lia.
  - unfold BirdWallCompatible. intuition lia.
  - eassumption.
Qed.

Lemma proof_of_count_echoes_entail_wit_13_12 : count_echoes_entail_wit_13_12.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_echoes_entail_wit_13_12_split_goal_1.
Qed.

Lemma proof_of_count_echoes_entail_wit_13_13_split_goal_1 : count_echoes_entail_wit_13_13_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || assumption).
  eapply bird_wall_table_skip__wall_control.
  - lia.
  - unfold BirdWallCompatible. intuition lia.
  - eassumption.
Qed.

Lemma proof_of_count_echoes_entail_wit_13_13 : count_echoes_entail_wit_13_13.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_echoes_entail_wit_13_13_split_goal_1.
Qed.

Lemma proof_of_count_echoes_entail_wit_14_split_goal_1 : count_echoes_entail_wit_14_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || assumption).
  all: assert (j = i) by lia.
  all: subst j; assumption.
Qed.

Lemma proof_of_count_echoes_entail_wit_14_split_goal_2 : count_echoes_entail_wit_14_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || assumption).
  all: pose proof (PreH12 i ltac:(lia)) as Hb.
  all: lia.
Qed.

Lemma proof_of_count_echoes_entail_wit_14_split_goal_3 : count_echoes_entail_wit_14_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || assumption).
  all: pose proof (PreH12 i ltac:(lia)) as Hb.
  all: lia.
Qed.

Lemma proof_of_count_echoes_entail_wit_14 : count_echoes_entail_wit_14.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_echoes_entail_wit_14_split_goal_1.
  - Goal_apply proof_of_count_echoes_entail_wit_14_split_goal_2.
  - Goal_apply proof_of_count_echoes_entail_wit_14_split_goal_3.
Qed.

Lemma proof_of_count_echoes_entail_wit_15_1_split_goal_1 : count_echoes_entail_wit_15_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof PreH25 as Hps. unfold BirdPowers in Hps.
  specialize (Hps difference ltac:(lia)).
  destruct Hps as [Hpower [Hips [Hsum [Hpsrange Hrest]]]].
  pose proof PreH27 as Htable. unfold BirdWallTable in Htable.
  destruct Htable as [Hbase [Hpast [Hactive [Hfuture Hrange]]]].
  specialize (Hactive ltac:(lia)).
  pose proof (Hrange i ltac:(lia)) as Hwsrange.
  try rewrite Z.rem_mod_nonneg by nia.
  eapply bird_wall_table_advance__wall_completion.
  - lia.
  - exact PreH18.
  - exact PreH27.
  - rewrite Hactive, Hpower, PreH22.
    symmetry. apply bird_wall_weight_real__wall_completion; try lia.
    apply PreH11. lia.
  - apply Z.mod_pos_bound. lia.
Qed.

Lemma proof_of_count_echoes_entail_wit_15_1_split_goal_2 : count_echoes_entail_wit_15_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto); try (rewrite Zlength_replace_Znth; assumption).
Qed.

Lemma proof_of_count_echoes_entail_wit_15_1 : count_echoes_entail_wit_15_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_echoes_entail_wit_15_1_split_goal_1.
  - Goal_apply proof_of_count_echoes_entail_wit_15_1_split_goal_2.
Qed.

Lemma proof_of_count_echoes_entail_wit_15_2_split_goal_1 : count_echoes_entail_wit_15_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof PreH25 as Hps. unfold BirdPowers in Hps.
  specialize (Hps (-difference) ltac:(lia)).
  destruct Hps as [Hpower [Hips [Hsum [Hpsrange [Hipsrange Hrest]]]]].
  replace (- -difference) with difference in Hips by lia.
  pose proof PreH27 as Htable. unfold BirdWallTable in Htable.
  destruct Htable as [Hbase [Hpast [Hactive [Hfuture Hrange]]]].
  specialize (Hactive ltac:(lia)).
  pose proof (Hrange i ltac:(lia)) as Hwsrange.
  try rewrite Z.rem_mod_nonneg by nia.
  eapply bird_wall_table_advance__wall_completion.
  - lia.
  - exact PreH18.
  - exact PreH27.
  - rewrite Hactive, Hips, PreH22.
    symmetry. apply bird_wall_weight_real__wall_completion; try lia.
    apply PreH11. lia.
  - apply Z.mod_pos_bound. lia.
Qed.

Lemma proof_of_count_echoes_entail_wit_15_2_split_goal_2 : count_echoes_entail_wit_15_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto); try (rewrite Zlength_replace_Znth; assumption).
Qed.

Lemma proof_of_count_echoes_entail_wit_15_2 : count_echoes_entail_wit_15_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_echoes_entail_wit_15_2_split_goal_1.
  - Goal_apply proof_of_count_echoes_entail_wit_15_2_split_goal_2.
Qed.

Lemma proof_of_count_echoes_entail_wit_15_3_split_goal_1 : count_echoes_entail_wit_15_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Ei : i=n+1) by lia.
  assert (Ej : j=n+1) by lia.
  rewrite Ei. replace (n+1+1) with (n+2) by lia.
  rewrite Ei, Ej in PreH26.
  apply bird_wall_table_sentinel__wall_completion.
  - lia.
  - exact PreH26.
  - apply bird_wall_weight_sentinel__wall_completion; lia.
Qed.

Lemma proof_of_count_echoes_entail_wit_15_3 : count_echoes_entail_wit_15_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_echoes_entail_wit_15_3_split_goal_1.
Qed.

Lemma proof_of_count_echoes_return_wit_1_split_goal_1 : count_echoes_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : i = n+2) by lia.
  assert (Htri : 0 <= n*(n+1)) by nia.
  unfold BirdWallTable in PreH26.
  destruct PreH26 as [_ [Hdone [_ [_ Hrange]]]].
  assert (Hw : 0 <= Znth (n+1) ws 0).
  { pose proof (Hrange (n+1) ltac:(lia)). lia. }
  assert (Hprod : 0 <= Znth (n+1) ws 0 * retval) by nia.
  specialize (Hdone (n+1) ltac:(lia)).
  unfold ModularPower in PreH3.
  rewrite (Z.quot_div_nonneg (n*(n+1)) 2 Htri ltac:(lia)) in PreH3.
  unfold BirdSpec.
  rewrite (Z.rem_mod_nonneg (Znth (n+1) ws 0 * retval) 1000000007 Hprod ltac:(lia)).
  rewrite Hdone, PreH3. symmetry.
  exact (bird_echo_finite_normalized_sum__singing_result a n p
    PreH10 ltac:(lia) PreH15 PreH14).
Qed.

Lemma proof_of_count_echoes_return_wit_1 : count_echoes_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_echoes_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_count_echoes_partial_solve_wit_85_pure_split_goal_1 : count_echoes_partial_solve_wit_85_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  all: (dump_pre_spatial;
        rewrite zdiv_equiv by nia;
        apply Z.div_pos; nia).
Qed.

Lemma proof_of_count_echoes_partial_solve_wit_85_pure_split_goal_2 : count_echoes_partial_solve_wit_85_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  all: (dump_pre_spatial;
        rewrite zdiv_equiv by nia;
        apply Z.div_le_upper_bound; nia).
Qed.

Lemma proof_of_count_echoes_partial_solve_wit_85_pure : count_echoes_partial_solve_wit_85_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_echoes_partial_solve_wit_85_pure_split_goal_1.
  - Goal_apply proof_of_count_echoes_partial_solve_wit_85_pure_split_goal_2.
Qed.
