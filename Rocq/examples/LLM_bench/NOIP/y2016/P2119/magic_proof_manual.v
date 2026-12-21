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
From SimpleC.EE.LLM_bench.NOIP.y2016.P2119 Require Import magic_goal.
From SimpleC.EE.LLM_bench.NOIP.y2016.P2119 Require Import magic_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2016.P2119.magic_lib.
Local Open Scope sac.

Lemma proof_of_magic_array_safety_wit_10_split_goal_1 : magic_array_safety_wit_10_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH13 x ltac:(lia)) as Hfreq.
  decompose [and] Hfreq.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_magic_array_safety_wit_10_split_goal_2 : magic_array_safety_wit_10_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH13 x ltac:(lia)) as Hfreq.
  decompose [and] Hfreq.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_magic_array_safety_wit_10 : magic_array_safety_wit_10.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_magic_array_safety_wit_10_split_goal_1.
  - Goal_apply proof_of_magic_array_safety_wit_10_split_goal_2.
Qed.

Lemma proof_of_magic_array_safety_wit_48_split_goal_1 : magic_array_safety_wit_48_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH17 (b - 2 * gap) ltac:(lia)) as Ha.
  pose proof (PreH17 b ltac:(lia)) as Hb.
  pose proof (PreH17 (b + 6 * gap + 1) ltac:(lia)) as Hc.
  pose proof (PreH17 (b + 6 * gap + 1 + gap) ltac:(lia)) as Hd.
  clear PreH13 PreH16 PreH17 PreH18.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  dump_pre_spatial.
  pose proof (operations_bounds__ab_safety m right_pairs
    (Znth (b - 2 * gap) f 0) (Znth b f 0)
    (Znth (b + 6 * gap + 1) f 0) (Znth (b + 6 * gap + 1 + gap) f 0)
    (Znth (b - 2 * gap) aa 0) (Znth b bb 0)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hsafe.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  lia.
Qed.

Lemma proof_of_magic_array_safety_wit_48_split_goal_2 : magic_array_safety_wit_48_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH17 (b - 2 * gap) ltac:(lia)) as Ha.
  pose proof (PreH17 b ltac:(lia)) as Hb.
  pose proof (PreH17 (b + 6 * gap + 1) ltac:(lia)) as Hc.
  pose proof (PreH17 (b + 6 * gap + 1 + gap) ltac:(lia)) as Hd.
  clear PreH13 PreH16 PreH17 PreH18.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  dump_pre_spatial.
  pose proof (operations_bounds__ab_safety m right_pairs
    (Znth (b - 2 * gap) f 0) (Znth b f 0)
    (Znth (b + 6 * gap + 1) f 0) (Znth (b + 6 * gap + 1 + gap) f 0)
    (Znth (b - 2 * gap) aa 0) (Znth b bb 0)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hsafe.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  lia.
Qed.

Lemma proof_of_magic_array_safety_wit_48 : magic_array_safety_wit_48.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_magic_array_safety_wit_48_split_goal_1.
  - Goal_apply proof_of_magic_array_safety_wit_48_split_goal_2.
Qed.

Lemma proof_of_magic_array_safety_wit_49_split_goal_1 : magic_array_safety_wit_49_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH17 (b - 2 * gap) ltac:(lia)) as Ha.
  pose proof (PreH17 b ltac:(lia)) as Hb.
  pose proof (PreH17 (b + 6 * gap + 1) ltac:(lia)) as Hc.
  pose proof (PreH17 (b + 6 * gap + 1 + gap) ltac:(lia)) as Hd.
  clear PreH13 PreH16 PreH17 PreH18.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  dump_pre_spatial.
  pose proof (operations_bounds__ab_safety m right_pairs
    (Znth (b - 2 * gap) f 0) (Znth b f 0)
    (Znth (b + 6 * gap + 1) f 0) (Znth (b + 6 * gap + 1 + gap) f 0)
    (Znth (b - 2 * gap) aa 0) (Znth b bb 0)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hsafe.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  lia.
Qed.

Lemma proof_of_magic_array_safety_wit_49_split_goal_2 : magic_array_safety_wit_49_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH17 (b - 2 * gap) ltac:(lia)) as Ha.
  pose proof (PreH17 b ltac:(lia)) as Hb.
  pose proof (PreH17 (b + 6 * gap + 1) ltac:(lia)) as Hc.
  pose proof (PreH17 (b + 6 * gap + 1 + gap) ltac:(lia)) as Hd.
  clear PreH13 PreH16 PreH17 PreH18.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  dump_pre_spatial.
  pose proof (operations_bounds__ab_safety m right_pairs
    (Znth (b - 2 * gap) f 0) (Znth b f 0)
    (Znth (b + 6 * gap + 1) f 0) (Znth (b + 6 * gap + 1 + gap) f 0)
    (Znth (b - 2 * gap) aa 0) (Znth b bb 0)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hsafe.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  lia.
Qed.

Lemma proof_of_magic_array_safety_wit_49 : magic_array_safety_wit_49.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_magic_array_safety_wit_49_split_goal_1.
  - Goal_apply proof_of_magic_array_safety_wit_49_split_goal_2.
Qed.

Lemma proof_of_magic_array_safety_wit_50_split_goal_1 : magic_array_safety_wit_50_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH17 (b - 2 * gap) ltac:(lia)) as Ha.
  pose proof (PreH17 b ltac:(lia)) as Hb.
  pose proof (PreH17 (b + 6 * gap + 1) ltac:(lia)) as Hc.
  pose proof (PreH17 (b + 6 * gap + 1 + gap) ltac:(lia)) as Hd.
  clear PreH13 PreH16 PreH17 PreH18.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  dump_pre_spatial.
  pose proof (operations_bounds__ab_safety m right_pairs
    (Znth (b - 2 * gap) f 0) (Znth b f 0)
    (Znth (b + 6 * gap + 1) f 0) (Znth (b + 6 * gap + 1 + gap) f 0)
    (Znth (b - 2 * gap) aa 0) (Znth b bb 0)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hsafe.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  lia.
Qed.

Lemma proof_of_magic_array_safety_wit_50_split_goal_2 : magic_array_safety_wit_50_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH17 (b - 2 * gap) ltac:(lia)) as Ha.
  pose proof (PreH17 b ltac:(lia)) as Hb.
  pose proof (PreH17 (b + 6 * gap + 1) ltac:(lia)) as Hc.
  pose proof (PreH17 (b + 6 * gap + 1 + gap) ltac:(lia)) as Hd.
  clear PreH13 PreH16 PreH17 PreH18.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  dump_pre_spatial.
  pose proof (operations_bounds__ab_safety m right_pairs
    (Znth (b - 2 * gap) f 0) (Znth b f 0)
    (Znth (b + 6 * gap + 1) f 0) (Znth (b + 6 * gap + 1 + gap) f 0)
    (Znth (b - 2 * gap) aa 0) (Znth b bb 0)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hsafe.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  lia.
Qed.

Lemma proof_of_magic_array_safety_wit_50 : magic_array_safety_wit_50.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_magic_array_safety_wit_50_split_goal_1.
  - Goal_apply proof_of_magic_array_safety_wit_50_split_goal_2.
Qed.

Lemma proof_of_magic_array_safety_wit_51_split_goal_1 : magic_array_safety_wit_51_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH17 (b - 2 * gap) ltac:(lia)) as Ha.
  pose proof (PreH17 b ltac:(lia)) as Hb.
  pose proof (PreH17 (b + 6 * gap + 1) ltac:(lia)) as Hc.
  pose proof (PreH17 (b + 6 * gap + 1 + gap) ltac:(lia)) as Hd.
  clear PreH13 PreH16 PreH17 PreH18.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  dump_pre_spatial.
  pose proof (operations_bounds__ab_safety m right_pairs
    (Znth (b - 2 * gap) f 0) (Znth b f 0)
    (Znth (b + 6 * gap + 1) f 0) (Znth (b + 6 * gap + 1 + gap) f 0)
    (Znth (b - 2 * gap) aa 0) (Znth b bb 0)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hsafe.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  lia.
Qed.

Lemma proof_of_magic_array_safety_wit_51_split_goal_2 : magic_array_safety_wit_51_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH17 (b - 2 * gap) ltac:(lia)) as Ha.
  pose proof (PreH17 b ltac:(lia)) as Hb.
  pose proof (PreH17 (b + 6 * gap + 1) ltac:(lia)) as Hc.
  pose proof (PreH17 (b + 6 * gap + 1 + gap) ltac:(lia)) as Hd.
  clear PreH13 PreH16 PreH17 PreH18.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  dump_pre_spatial.
  pose proof (operations_bounds__ab_safety m right_pairs
    (Znth (b - 2 * gap) f 0) (Znth b f 0)
    (Znth (b + 6 * gap + 1) f 0) (Znth (b + 6 * gap + 1 + gap) f 0)
    (Znth (b - 2 * gap) aa 0) (Znth b bb 0)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hsafe.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  lia.
Qed.

Lemma proof_of_magic_array_safety_wit_51 : magic_array_safety_wit_51.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_magic_array_safety_wit_51_split_goal_1.
  - Goal_apply proof_of_magic_array_safety_wit_51_split_goal_2.
Qed.

Lemma proof_of_magic_array_safety_wit_52_split_goal_1 : magic_array_safety_wit_52_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH17 (b - 2 * gap) ltac:(lia)) as Ha.
  pose proof (PreH17 b ltac:(lia)) as Hb.
  pose proof (PreH17 (b + 6 * gap + 1) ltac:(lia)) as Hc.
  pose proof (PreH17 (b + 6 * gap + 1 + gap) ltac:(lia)) as Hd.
  clear PreH13 PreH16 PreH17 PreH18.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  dump_pre_spatial.
  pose proof (operations_bounds__ab_safety m right_pairs
    (Znth (b - 2 * gap) f 0) (Znth b f 0)
    (Znth (b + 6 * gap + 1) f 0) (Znth (b + 6 * gap + 1 + gap) f 0)
    (Znth (b - 2 * gap) aa 0) (Znth b bb 0)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hsafe.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  lia.
Qed.

Lemma proof_of_magic_array_safety_wit_52_split_goal_2 : magic_array_safety_wit_52_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH17 (b - 2 * gap) ltac:(lia)) as Ha.
  pose proof (PreH17 b ltac:(lia)) as Hb.
  pose proof (PreH17 (b + 6 * gap + 1) ltac:(lia)) as Hc.
  pose proof (PreH17 (b + 6 * gap + 1 + gap) ltac:(lia)) as Hd.
  clear PreH13 PreH16 PreH17 PreH18.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  dump_pre_spatial.
  pose proof (operations_bounds__ab_safety m right_pairs
    (Znth (b - 2 * gap) f 0) (Znth b f 0)
    (Znth (b + 6 * gap + 1) f 0) (Znth (b + 6 * gap + 1 + gap) f 0)
    (Znth (b - 2 * gap) aa 0) (Znth b bb 0)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hsafe.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  lia.
Qed.

Lemma proof_of_magic_array_safety_wit_52 : magic_array_safety_wit_52.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_magic_array_safety_wit_52_split_goal_1.
  - Goal_apply proof_of_magic_array_safety_wit_52_split_goal_2.
Qed.

Lemma proof_of_magic_array_safety_wit_53_split_goal_1 : magic_array_safety_wit_53_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH17 (b - 2 * gap) ltac:(lia)) as Ha.
  pose proof (PreH17 b ltac:(lia)) as Hb.
  pose proof (PreH17 (b + 6 * gap + 1) ltac:(lia)) as Hc.
  pose proof (PreH17 (b + 6 * gap + 1 + gap) ltac:(lia)) as Hd.
  clear PreH13 PreH16 PreH17 PreH18.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  dump_pre_spatial.
  pose proof (operations_bounds__ab_safety m right_pairs
    (Znth (b - 2 * gap) f 0) (Znth b f 0)
    (Znth (b + 6 * gap + 1) f 0) (Znth (b + 6 * gap + 1 + gap) f 0)
    (Znth (b - 2 * gap) aa 0) (Znth b bb 0)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hsafe.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  lia.
Qed.

Lemma proof_of_magic_array_safety_wit_53_split_goal_2 : magic_array_safety_wit_53_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH17 (b - 2 * gap) ltac:(lia)) as Ha.
  pose proof (PreH17 b ltac:(lia)) as Hb.
  pose proof (PreH17 (b + 6 * gap + 1) ltac:(lia)) as Hc.
  pose proof (PreH17 (b + 6 * gap + 1 + gap) ltac:(lia)) as Hd.
  clear PreH13 PreH16 PreH17 PreH18.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  dump_pre_spatial.
  pose proof (operations_bounds__ab_safety m right_pairs
    (Znth (b - 2 * gap) f 0) (Znth b f 0)
    (Znth (b + 6 * gap + 1) f 0) (Znth (b + 6 * gap + 1 + gap) f 0)
    (Znth (b - 2 * gap) aa 0) (Znth b bb 0)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hsafe.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  lia.
Qed.

Lemma proof_of_magic_array_safety_wit_53 : magic_array_safety_wit_53.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_magic_array_safety_wit_53_split_goal_1.
  - Goal_apply proof_of_magic_array_safety_wit_53_split_goal_2.
Qed.

Lemma proof_of_magic_array_safety_wit_71_split_goal_1 : magic_array_safety_wit_71_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  clear PreH14 PreH17 PreH20 PreH22.
  assert (Hm2 : 0 <= m * m <= 1600000000).
  { split.
    - apply Z.mul_nonneg_nonneg; lia.
    - change (m * m <= 40000 * 40000).
      apply Z.mul_le_mono_nonneg; lia. }
  assert (Hm3 : 0 <= m * m * m <= 64000000000000).
  { split.
    - apply Z.mul_nonneg_nonneg; lia.
    - change (m * m * m <= 1600000000 * 40000).
      apply Z.mul_le_mono_nonneg; lia. }
  assert (Hfa : 0 <= Znth (c - 6 * gap - 1 - 2 * gap) f 0 <= 40000).
  { pose proof (PreH21 (c - 6 * gap - 1 - 2 * gap) ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hfb : 0 <= Znth (c - 6 * gap - 1) f 0 <= 40000).
  { pose proof (PreH21 (c - 6 * gap - 1) ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hfc : 0 <= Znth c f 0 <= 40000).
  { pose proof (PreH21 c ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hfd : 0 <= Znth (c + gap) f 0 <= 40000).
  { pose proof (PreH21 (c + gap) ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hcc : 0 <= Znth c cc 0 <= 64000000000000).
  { pose proof (PreH21 c ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hdd : 0 <= Znth (c + gap) dd 0 <= 64000000000000).
  { pose proof (PreH21 (c + gap) ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hleft : 0 <= left_pairs <= 1600000000) by lia.
  clear - Hfa Hfb Hfc Hfd Hcc Hdd Hleft.
  assert (Hab : 0 <= Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                         Znth (c - 6 * gap - 1) f 0 <= 1600000000).
  { split.
    - apply Z.mul_nonneg_nonneg; lia.
    - change (Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
              Znth (c - 6 * gap - 1) f 0 <= 40000 * 40000).
      apply Z.mul_le_mono_nonneg; lia. }
  assert (Hnew : 0 <= left_pairs +
                      Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                      Znth (c - 6 * gap - 1) f 0 <= 3200000000) by lia.
  assert (HCprod : 0 <= Znth (c + gap) f 0 *
                   (left_pairs + Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                                 Znth (c - 6 * gap - 1) f 0) <= 128000000000000).
  { split.
    - apply Z.mul_nonneg_nonneg; lia.
    - change (Znth (c + gap) f 0 *
              (left_pairs + Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                            Znth (c - 6 * gap - 1) f 0) <= 40000 * 3200000000).
      apply Z.mul_le_mono_nonneg; lia. }
  assert (HDprod : 0 <= Znth c f 0 *
                   (left_pairs + Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                                 Znth (c - 6 * gap - 1) f 0) <= 128000000000000).
  { split.
    - apply Z.mul_nonneg_nonneg; lia.
    - change (Znth c f 0 *
              (left_pairs + Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                            Znth (c - 6 * gap - 1) f 0) <= 40000 * 3200000000).
      apply Z.mul_le_mono_nonneg; lia. }
  lia.
Qed.

Lemma proof_of_magic_array_safety_wit_71_split_goal_2 : magic_array_safety_wit_71_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  clear PreH14 PreH17 PreH20 PreH22.
  assert (Hm2 : 0 <= m * m <= 1600000000).
  { split.
    - apply Z.mul_nonneg_nonneg; lia.
    - change (m * m <= 40000 * 40000).
      apply Z.mul_le_mono_nonneg; lia. }
  assert (Hm3 : 0 <= m * m * m <= 64000000000000).
  { split.
    - apply Z.mul_nonneg_nonneg; lia.
    - change (m * m * m <= 1600000000 * 40000).
      apply Z.mul_le_mono_nonneg; lia. }
  assert (Hfa : 0 <= Znth (c - 6 * gap - 1 - 2 * gap) f 0 <= 40000).
  { pose proof (PreH21 (c - 6 * gap - 1 - 2 * gap) ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hfb : 0 <= Znth (c - 6 * gap - 1) f 0 <= 40000).
  { pose proof (PreH21 (c - 6 * gap - 1) ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hfc : 0 <= Znth c f 0 <= 40000).
  { pose proof (PreH21 c ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hfd : 0 <= Znth (c + gap) f 0 <= 40000).
  { pose proof (PreH21 (c + gap) ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hcc : 0 <= Znth c cc 0 <= 64000000000000).
  { pose proof (PreH21 c ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hdd : 0 <= Znth (c + gap) dd 0 <= 64000000000000).
  { pose proof (PreH21 (c + gap) ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hleft : 0 <= left_pairs <= 1600000000) by lia.
  clear - Hfa Hfb Hfc Hfd Hcc Hdd Hleft.
  assert (Hab : 0 <= Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                         Znth (c - 6 * gap - 1) f 0 <= 1600000000).
  { split.
    - apply Z.mul_nonneg_nonneg; lia.
    - change (Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
              Znth (c - 6 * gap - 1) f 0 <= 40000 * 40000).
      apply Z.mul_le_mono_nonneg; lia. }
  assert (Hnew : 0 <= left_pairs +
                      Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                      Znth (c - 6 * gap - 1) f 0 <= 3200000000) by lia.
  assert (HCprod : 0 <= Znth (c + gap) f 0 *
                   (left_pairs + Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                                 Znth (c - 6 * gap - 1) f 0) <= 128000000000000).
  { split.
    - apply Z.mul_nonneg_nonneg; lia.
    - change (Znth (c + gap) f 0 *
              (left_pairs + Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                            Znth (c - 6 * gap - 1) f 0) <= 40000 * 3200000000).
      apply Z.mul_le_mono_nonneg; lia. }
  assert (HDprod : 0 <= Znth c f 0 *
                   (left_pairs + Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                                 Znth (c - 6 * gap - 1) f 0) <= 128000000000000).
  { split.
    - apply Z.mul_nonneg_nonneg; lia.
    - change (Znth c f 0 *
              (left_pairs + Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                            Znth (c - 6 * gap - 1) f 0) <= 40000 * 3200000000).
      apply Z.mul_le_mono_nonneg; lia. }
  lia.
Qed.

Lemma proof_of_magic_array_safety_wit_71 : magic_array_safety_wit_71.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_magic_array_safety_wit_71_split_goal_1.
  - Goal_apply proof_of_magic_array_safety_wit_71_split_goal_2.
Qed.

Lemma proof_of_magic_array_safety_wit_72_split_goal_1 : magic_array_safety_wit_72_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  clear PreH14 PreH17 PreH20 PreH22.
  assert (Hm2 : 0 <= m * m <= 1600000000).
  { split.
    - apply Z.mul_nonneg_nonneg; lia.
    - change (m * m <= 40000 * 40000).
      apply Z.mul_le_mono_nonneg; lia. }
  assert (Hm3 : 0 <= m * m * m <= 64000000000000).
  { split.
    - apply Z.mul_nonneg_nonneg; lia.
    - change (m * m * m <= 1600000000 * 40000).
      apply Z.mul_le_mono_nonneg; lia. }
  assert (Hfa : 0 <= Znth (c - 6 * gap - 1 - 2 * gap) f 0 <= 40000).
  { pose proof (PreH21 (c - 6 * gap - 1 - 2 * gap) ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hfb : 0 <= Znth (c - 6 * gap - 1) f 0 <= 40000).
  { pose proof (PreH21 (c - 6 * gap - 1) ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hfc : 0 <= Znth c f 0 <= 40000).
  { pose proof (PreH21 c ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hfd : 0 <= Znth (c + gap) f 0 <= 40000).
  { pose proof (PreH21 (c + gap) ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hcc : 0 <= Znth c cc 0 <= 64000000000000).
  { pose proof (PreH21 c ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hdd : 0 <= Znth (c + gap) dd 0 <= 64000000000000).
  { pose proof (PreH21 (c + gap) ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hleft : 0 <= left_pairs <= 1600000000) by lia.
  clear - Hfa Hfb Hfc Hfd Hcc Hdd Hleft.
  assert (Hab : 0 <= Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                         Znth (c - 6 * gap - 1) f 0 <= 1600000000).
  { split.
    - apply Z.mul_nonneg_nonneg; lia.
    - change (Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
              Znth (c - 6 * gap - 1) f 0 <= 40000 * 40000).
      apply Z.mul_le_mono_nonneg; lia. }
  assert (Hnew : 0 <= left_pairs +
                      Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                      Znth (c - 6 * gap - 1) f 0 <= 3200000000) by lia.
  assert (HCprod : 0 <= Znth (c + gap) f 0 *
                   (left_pairs + Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                                 Znth (c - 6 * gap - 1) f 0) <= 128000000000000).
  { split.
    - apply Z.mul_nonneg_nonneg; lia.
    - change (Znth (c + gap) f 0 *
              (left_pairs + Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                            Znth (c - 6 * gap - 1) f 0) <= 40000 * 3200000000).
      apply Z.mul_le_mono_nonneg; lia. }
  assert (HDprod : 0 <= Znth c f 0 *
                   (left_pairs + Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                                 Znth (c - 6 * gap - 1) f 0) <= 128000000000000).
  { split.
    - apply Z.mul_nonneg_nonneg; lia.
    - change (Znth c f 0 *
              (left_pairs + Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                            Znth (c - 6 * gap - 1) f 0) <= 40000 * 3200000000).
      apply Z.mul_le_mono_nonneg; lia. }
  lia.
Qed.

Lemma proof_of_magic_array_safety_wit_72_split_goal_2 : magic_array_safety_wit_72_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  clear PreH14 PreH17 PreH20 PreH22.
  assert (Hm2 : 0 <= m * m <= 1600000000).
  { split.
    - apply Z.mul_nonneg_nonneg; lia.
    - change (m * m <= 40000 * 40000).
      apply Z.mul_le_mono_nonneg; lia. }
  assert (Hm3 : 0 <= m * m * m <= 64000000000000).
  { split.
    - apply Z.mul_nonneg_nonneg; lia.
    - change (m * m * m <= 1600000000 * 40000).
      apply Z.mul_le_mono_nonneg; lia. }
  assert (Hfa : 0 <= Znth (c - 6 * gap - 1 - 2 * gap) f 0 <= 40000).
  { pose proof (PreH21 (c - 6 * gap - 1 - 2 * gap) ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hfb : 0 <= Znth (c - 6 * gap - 1) f 0 <= 40000).
  { pose proof (PreH21 (c - 6 * gap - 1) ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hfc : 0 <= Znth c f 0 <= 40000).
  { pose proof (PreH21 c ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hfd : 0 <= Znth (c + gap) f 0 <= 40000).
  { pose proof (PreH21 (c + gap) ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hcc : 0 <= Znth c cc 0 <= 64000000000000).
  { pose proof (PreH21 c ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hdd : 0 <= Znth (c + gap) dd 0 <= 64000000000000).
  { pose proof (PreH21 (c + gap) ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hleft : 0 <= left_pairs <= 1600000000) by lia.
  clear - Hfa Hfb Hfc Hfd Hcc Hdd Hleft.
  assert (Hab : 0 <= Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                         Znth (c - 6 * gap - 1) f 0 <= 1600000000).
  { split.
    - apply Z.mul_nonneg_nonneg; lia.
    - change (Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
              Znth (c - 6 * gap - 1) f 0 <= 40000 * 40000).
      apply Z.mul_le_mono_nonneg; lia. }
  assert (Hnew : 0 <= left_pairs +
                      Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                      Znth (c - 6 * gap - 1) f 0 <= 3200000000) by lia.
  assert (HCprod : 0 <= Znth (c + gap) f 0 *
                   (left_pairs + Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                                 Znth (c - 6 * gap - 1) f 0) <= 128000000000000).
  { split.
    - apply Z.mul_nonneg_nonneg; lia.
    - change (Znth (c + gap) f 0 *
              (left_pairs + Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                            Znth (c - 6 * gap - 1) f 0) <= 40000 * 3200000000).
      apply Z.mul_le_mono_nonneg; lia. }
  assert (HDprod : 0 <= Znth c f 0 *
                   (left_pairs + Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                                 Znth (c - 6 * gap - 1) f 0) <= 128000000000000).
  { split.
    - apply Z.mul_nonneg_nonneg; lia.
    - change (Znth c f 0 *
              (left_pairs + Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                            Znth (c - 6 * gap - 1) f 0) <= 40000 * 3200000000).
      apply Z.mul_le_mono_nonneg; lia. }
  lia.
Qed.

Lemma proof_of_magic_array_safety_wit_72 : magic_array_safety_wit_72.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_magic_array_safety_wit_72_split_goal_1.
  - Goal_apply proof_of_magic_array_safety_wit_72_split_goal_2.
Qed.

Lemma proof_of_magic_array_safety_wit_73_split_goal_1 : magic_array_safety_wit_73_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  clear PreH14 PreH17 PreH20 PreH22.
  assert (Hm2 : 0 <= m * m <= 1600000000).
  { split.
    - apply Z.mul_nonneg_nonneg; lia.
    - change (m * m <= 40000 * 40000).
      apply Z.mul_le_mono_nonneg; lia. }
  assert (Hm3 : 0 <= m * m * m <= 64000000000000).
  { split.
    - apply Z.mul_nonneg_nonneg; lia.
    - change (m * m * m <= 1600000000 * 40000).
      apply Z.mul_le_mono_nonneg; lia. }
  assert (Hfa : 0 <= Znth (c - 6 * gap - 1 - 2 * gap) f 0 <= 40000).
  { pose proof (PreH21 (c - 6 * gap - 1 - 2 * gap) ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hfb : 0 <= Znth (c - 6 * gap - 1) f 0 <= 40000).
  { pose proof (PreH21 (c - 6 * gap - 1) ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hfc : 0 <= Znth c f 0 <= 40000).
  { pose proof (PreH21 c ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hfd : 0 <= Znth (c + gap) f 0 <= 40000).
  { pose proof (PreH21 (c + gap) ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hcc : 0 <= Znth c cc 0 <= 64000000000000).
  { pose proof (PreH21 c ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hdd : 0 <= Znth (c + gap) dd 0 <= 64000000000000).
  { pose proof (PreH21 (c + gap) ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hleft : 0 <= left_pairs <= 1600000000) by lia.
  clear - Hfa Hfb Hfc Hfd Hcc Hdd Hleft.
  assert (Hab : 0 <= Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                         Znth (c - 6 * gap - 1) f 0 <= 1600000000).
  { split.
    - apply Z.mul_nonneg_nonneg; lia.
    - change (Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
              Znth (c - 6 * gap - 1) f 0 <= 40000 * 40000).
      apply Z.mul_le_mono_nonneg; lia. }
  assert (Hnew : 0 <= left_pairs +
                      Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                      Znth (c - 6 * gap - 1) f 0 <= 3200000000) by lia.
  assert (HCprod : 0 <= Znth (c + gap) f 0 *
                   (left_pairs + Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                                 Znth (c - 6 * gap - 1) f 0) <= 128000000000000).
  { split.
    - apply Z.mul_nonneg_nonneg; lia.
    - change (Znth (c + gap) f 0 *
              (left_pairs + Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                            Znth (c - 6 * gap - 1) f 0) <= 40000 * 3200000000).
      apply Z.mul_le_mono_nonneg; lia. }
  assert (HDprod : 0 <= Znth c f 0 *
                   (left_pairs + Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                                 Znth (c - 6 * gap - 1) f 0) <= 128000000000000).
  { split.
    - apply Z.mul_nonneg_nonneg; lia.
    - change (Znth c f 0 *
              (left_pairs + Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                            Znth (c - 6 * gap - 1) f 0) <= 40000 * 3200000000).
      apply Z.mul_le_mono_nonneg; lia. }
  lia.
Qed.

Lemma proof_of_magic_array_safety_wit_73_split_goal_2 : magic_array_safety_wit_73_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  clear PreH14 PreH17 PreH20 PreH22.
  assert (Hm2 : 0 <= m * m <= 1600000000).
  { split.
    - apply Z.mul_nonneg_nonneg; lia.
    - change (m * m <= 40000 * 40000).
      apply Z.mul_le_mono_nonneg; lia. }
  assert (Hm3 : 0 <= m * m * m <= 64000000000000).
  { split.
    - apply Z.mul_nonneg_nonneg; lia.
    - change (m * m * m <= 1600000000 * 40000).
      apply Z.mul_le_mono_nonneg; lia. }
  assert (Hfa : 0 <= Znth (c - 6 * gap - 1 - 2 * gap) f 0 <= 40000).
  { pose proof (PreH21 (c - 6 * gap - 1 - 2 * gap) ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hfb : 0 <= Znth (c - 6 * gap - 1) f 0 <= 40000).
  { pose proof (PreH21 (c - 6 * gap - 1) ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hfc : 0 <= Znth c f 0 <= 40000).
  { pose proof (PreH21 c ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hfd : 0 <= Znth (c + gap) f 0 <= 40000).
  { pose proof (PreH21 (c + gap) ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hcc : 0 <= Znth c cc 0 <= 64000000000000).
  { pose proof (PreH21 c ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hdd : 0 <= Znth (c + gap) dd 0 <= 64000000000000).
  { pose proof (PreH21 (c + gap) ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hleft : 0 <= left_pairs <= 1600000000) by lia.
  clear - Hfa Hfb Hfc Hfd Hcc Hdd Hleft.
  assert (Hab : 0 <= Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                         Znth (c - 6 * gap - 1) f 0 <= 1600000000).
  { split.
    - apply Z.mul_nonneg_nonneg; lia.
    - change (Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
              Znth (c - 6 * gap - 1) f 0 <= 40000 * 40000).
      apply Z.mul_le_mono_nonneg; lia. }
  assert (Hnew : 0 <= left_pairs +
                      Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                      Znth (c - 6 * gap - 1) f 0 <= 3200000000) by lia.
  assert (HCprod : 0 <= Znth (c + gap) f 0 *
                   (left_pairs + Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                                 Znth (c - 6 * gap - 1) f 0) <= 128000000000000).
  { split.
    - apply Z.mul_nonneg_nonneg; lia.
    - change (Znth (c + gap) f 0 *
              (left_pairs + Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                            Znth (c - 6 * gap - 1) f 0) <= 40000 * 3200000000).
      apply Z.mul_le_mono_nonneg; lia. }
  assert (HDprod : 0 <= Znth c f 0 *
                   (left_pairs + Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                                 Znth (c - 6 * gap - 1) f 0) <= 128000000000000).
  { split.
    - apply Z.mul_nonneg_nonneg; lia.
    - change (Znth c f 0 *
              (left_pairs + Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                            Znth (c - 6 * gap - 1) f 0) <= 40000 * 3200000000).
      apply Z.mul_le_mono_nonneg; lia. }
  lia.
Qed.

Lemma proof_of_magic_array_safety_wit_73 : magic_array_safety_wit_73.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_magic_array_safety_wit_73_split_goal_1.
  - Goal_apply proof_of_magic_array_safety_wit_73_split_goal_2.
Qed.

Lemma proof_of_magic_array_safety_wit_74_split_goal_1 : magic_array_safety_wit_74_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  clear PreH14 PreH17 PreH20 PreH22.
  assert (Hm2 : 0 <= m * m <= 1600000000).
  { split.
    - apply Z.mul_nonneg_nonneg; lia.
    - change (m * m <= 40000 * 40000).
      apply Z.mul_le_mono_nonneg; lia. }
  assert (Hm3 : 0 <= m * m * m <= 64000000000000).
  { split.
    - apply Z.mul_nonneg_nonneg; lia.
    - change (m * m * m <= 1600000000 * 40000).
      apply Z.mul_le_mono_nonneg; lia. }
  assert (Hfa : 0 <= Znth (c - 6 * gap - 1 - 2 * gap) f 0 <= 40000).
  { pose proof (PreH21 (c - 6 * gap - 1 - 2 * gap) ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hfb : 0 <= Znth (c - 6 * gap - 1) f 0 <= 40000).
  { pose proof (PreH21 (c - 6 * gap - 1) ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hfc : 0 <= Znth c f 0 <= 40000).
  { pose proof (PreH21 c ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hfd : 0 <= Znth (c + gap) f 0 <= 40000).
  { pose proof (PreH21 (c + gap) ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hcc : 0 <= Znth c cc 0 <= 64000000000000).
  { pose proof (PreH21 c ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hdd : 0 <= Znth (c + gap) dd 0 <= 64000000000000).
  { pose proof (PreH21 (c + gap) ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hleft : 0 <= left_pairs <= 1600000000) by lia.
  clear - Hfa Hfb Hfc Hfd Hcc Hdd Hleft.
  assert (Hab : 0 <= Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                         Znth (c - 6 * gap - 1) f 0 <= 1600000000).
  { split.
    - apply Z.mul_nonneg_nonneg; lia.
    - change (Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
              Znth (c - 6 * gap - 1) f 0 <= 40000 * 40000).
      apply Z.mul_le_mono_nonneg; lia. }
  assert (Hnew : 0 <= left_pairs +
                      Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                      Znth (c - 6 * gap - 1) f 0 <= 3200000000) by lia.
  assert (HCprod : 0 <= Znth (c + gap) f 0 *
                   (left_pairs + Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                                 Znth (c - 6 * gap - 1) f 0) <= 128000000000000).
  { split.
    - apply Z.mul_nonneg_nonneg; lia.
    - change (Znth (c + gap) f 0 *
              (left_pairs + Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                            Znth (c - 6 * gap - 1) f 0) <= 40000 * 3200000000).
      apply Z.mul_le_mono_nonneg; lia. }
  assert (HDprod : 0 <= Znth c f 0 *
                   (left_pairs + Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                                 Znth (c - 6 * gap - 1) f 0) <= 128000000000000).
  { split.
    - apply Z.mul_nonneg_nonneg; lia.
    - change (Znth c f 0 *
              (left_pairs + Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                            Znth (c - 6 * gap - 1) f 0) <= 40000 * 3200000000).
      apply Z.mul_le_mono_nonneg; lia. }
  lia.
Qed.

Lemma proof_of_magic_array_safety_wit_74_split_goal_2 : magic_array_safety_wit_74_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  clear PreH14 PreH17 PreH20 PreH22.
  assert (Hm2 : 0 <= m * m <= 1600000000).
  { split.
    - apply Z.mul_nonneg_nonneg; lia.
    - change (m * m <= 40000 * 40000).
      apply Z.mul_le_mono_nonneg; lia. }
  assert (Hm3 : 0 <= m * m * m <= 64000000000000).
  { split.
    - apply Z.mul_nonneg_nonneg; lia.
    - change (m * m * m <= 1600000000 * 40000).
      apply Z.mul_le_mono_nonneg; lia. }
  assert (Hfa : 0 <= Znth (c - 6 * gap - 1 - 2 * gap) f 0 <= 40000).
  { pose proof (PreH21 (c - 6 * gap - 1 - 2 * gap) ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hfb : 0 <= Znth (c - 6 * gap - 1) f 0 <= 40000).
  { pose proof (PreH21 (c - 6 * gap - 1) ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hfc : 0 <= Znth c f 0 <= 40000).
  { pose proof (PreH21 c ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hfd : 0 <= Znth (c + gap) f 0 <= 40000).
  { pose proof (PreH21 (c + gap) ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hcc : 0 <= Znth c cc 0 <= 64000000000000).
  { pose proof (PreH21 c ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hdd : 0 <= Znth (c + gap) dd 0 <= 64000000000000).
  { pose proof (PreH21 (c + gap) ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hleft : 0 <= left_pairs <= 1600000000) by lia.
  clear - Hfa Hfb Hfc Hfd Hcc Hdd Hleft.
  assert (Hab : 0 <= Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                         Znth (c - 6 * gap - 1) f 0 <= 1600000000).
  { split.
    - apply Z.mul_nonneg_nonneg; lia.
    - change (Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
              Znth (c - 6 * gap - 1) f 0 <= 40000 * 40000).
      apply Z.mul_le_mono_nonneg; lia. }
  assert (Hnew : 0 <= left_pairs +
                      Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                      Znth (c - 6 * gap - 1) f 0 <= 3200000000) by lia.
  assert (HCprod : 0 <= Znth (c + gap) f 0 *
                   (left_pairs + Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                                 Znth (c - 6 * gap - 1) f 0) <= 128000000000000).
  { split.
    - apply Z.mul_nonneg_nonneg; lia.
    - change (Znth (c + gap) f 0 *
              (left_pairs + Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                            Znth (c - 6 * gap - 1) f 0) <= 40000 * 3200000000).
      apply Z.mul_le_mono_nonneg; lia. }
  assert (HDprod : 0 <= Znth c f 0 *
                   (left_pairs + Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                                 Znth (c - 6 * gap - 1) f 0) <= 128000000000000).
  { split.
    - apply Z.mul_nonneg_nonneg; lia.
    - change (Znth c f 0 *
              (left_pairs + Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                            Znth (c - 6 * gap - 1) f 0) <= 40000 * 3200000000).
      apply Z.mul_le_mono_nonneg; lia. }
  lia.
Qed.

Lemma proof_of_magic_array_safety_wit_74 : magic_array_safety_wit_74.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_magic_array_safety_wit_74_split_goal_1.
  - Goal_apply proof_of_magic_array_safety_wit_74_split_goal_2.
Qed.

Lemma proof_of_magic_array_safety_wit_75_split_goal_1 : magic_array_safety_wit_75_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  clear PreH14 PreH17 PreH20 PreH22.
  assert (Hm2 : 0 <= m * m <= 1600000000).
  { split.
    - apply Z.mul_nonneg_nonneg; lia.
    - change (m * m <= 40000 * 40000).
      apply Z.mul_le_mono_nonneg; lia. }
  assert (Hm3 : 0 <= m * m * m <= 64000000000000).
  { split.
    - apply Z.mul_nonneg_nonneg; lia.
    - change (m * m * m <= 1600000000 * 40000).
      apply Z.mul_le_mono_nonneg; lia. }
  assert (Hfa : 0 <= Znth (c - 6 * gap - 1 - 2 * gap) f 0 <= 40000).
  { pose proof (PreH21 (c - 6 * gap - 1 - 2 * gap) ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hfb : 0 <= Znth (c - 6 * gap - 1) f 0 <= 40000).
  { pose proof (PreH21 (c - 6 * gap - 1) ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hfc : 0 <= Znth c f 0 <= 40000).
  { pose proof (PreH21 c ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hfd : 0 <= Znth (c + gap) f 0 <= 40000).
  { pose proof (PreH21 (c + gap) ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hcc : 0 <= Znth c cc 0 <= 64000000000000).
  { pose proof (PreH21 c ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hdd : 0 <= Znth (c + gap) dd 0 <= 64000000000000).
  { pose proof (PreH21 (c + gap) ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hleft : 0 <= left_pairs <= 1600000000) by lia.
  clear - Hfa Hfb Hfc Hfd Hcc Hdd Hleft.
  assert (Hab : 0 <= Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                         Znth (c - 6 * gap - 1) f 0 <= 1600000000).
  { split.
    - apply Z.mul_nonneg_nonneg; lia.
    - change (Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
              Znth (c - 6 * gap - 1) f 0 <= 40000 * 40000).
      apply Z.mul_le_mono_nonneg; lia. }
  assert (Hnew : 0 <= left_pairs +
                      Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                      Znth (c - 6 * gap - 1) f 0 <= 3200000000) by lia.
  assert (HCprod : 0 <= Znth (c + gap) f 0 *
                   (left_pairs + Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                                 Znth (c - 6 * gap - 1) f 0) <= 128000000000000).
  { split.
    - apply Z.mul_nonneg_nonneg; lia.
    - change (Znth (c + gap) f 0 *
              (left_pairs + Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                            Znth (c - 6 * gap - 1) f 0) <= 40000 * 3200000000).
      apply Z.mul_le_mono_nonneg; lia. }
  assert (HDprod : 0 <= Znth c f 0 *
                   (left_pairs + Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                                 Znth (c - 6 * gap - 1) f 0) <= 128000000000000).
  { split.
    - apply Z.mul_nonneg_nonneg; lia.
    - change (Znth c f 0 *
              (left_pairs + Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                            Znth (c - 6 * gap - 1) f 0) <= 40000 * 3200000000).
      apply Z.mul_le_mono_nonneg; lia. }
  lia.
Qed.

Lemma proof_of_magic_array_safety_wit_75_split_goal_2 : magic_array_safety_wit_75_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  clear PreH14 PreH17 PreH20 PreH22.
  assert (Hm2 : 0 <= m * m <= 1600000000).
  { split.
    - apply Z.mul_nonneg_nonneg; lia.
    - change (m * m <= 40000 * 40000).
      apply Z.mul_le_mono_nonneg; lia. }
  assert (Hm3 : 0 <= m * m * m <= 64000000000000).
  { split.
    - apply Z.mul_nonneg_nonneg; lia.
    - change (m * m * m <= 1600000000 * 40000).
      apply Z.mul_le_mono_nonneg; lia. }
  assert (Hfa : 0 <= Znth (c - 6 * gap - 1 - 2 * gap) f 0 <= 40000).
  { pose proof (PreH21 (c - 6 * gap - 1 - 2 * gap) ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hfb : 0 <= Znth (c - 6 * gap - 1) f 0 <= 40000).
  { pose proof (PreH21 (c - 6 * gap - 1) ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hfc : 0 <= Znth c f 0 <= 40000).
  { pose proof (PreH21 c ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hfd : 0 <= Znth (c + gap) f 0 <= 40000).
  { pose proof (PreH21 (c + gap) ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hcc : 0 <= Znth c cc 0 <= 64000000000000).
  { pose proof (PreH21 c ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hdd : 0 <= Znth (c + gap) dd 0 <= 64000000000000).
  { pose proof (PreH21 (c + gap) ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hleft : 0 <= left_pairs <= 1600000000) by lia.
  clear - Hfa Hfb Hfc Hfd Hcc Hdd Hleft.
  assert (Hab : 0 <= Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                         Znth (c - 6 * gap - 1) f 0 <= 1600000000).
  { split.
    - apply Z.mul_nonneg_nonneg; lia.
    - change (Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
              Znth (c - 6 * gap - 1) f 0 <= 40000 * 40000).
      apply Z.mul_le_mono_nonneg; lia. }
  assert (Hnew : 0 <= left_pairs +
                      Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                      Znth (c - 6 * gap - 1) f 0 <= 3200000000) by lia.
  assert (HCprod : 0 <= Znth (c + gap) f 0 *
                   (left_pairs + Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                                 Znth (c - 6 * gap - 1) f 0) <= 128000000000000).
  { split.
    - apply Z.mul_nonneg_nonneg; lia.
    - change (Znth (c + gap) f 0 *
              (left_pairs + Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                            Znth (c - 6 * gap - 1) f 0) <= 40000 * 3200000000).
      apply Z.mul_le_mono_nonneg; lia. }
  assert (HDprod : 0 <= Znth c f 0 *
                   (left_pairs + Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                                 Znth (c - 6 * gap - 1) f 0) <= 128000000000000).
  { split.
    - apply Z.mul_nonneg_nonneg; lia.
    - change (Znth c f 0 *
              (left_pairs + Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                            Znth (c - 6 * gap - 1) f 0) <= 40000 * 3200000000).
      apply Z.mul_le_mono_nonneg; lia. }
  lia.
Qed.

Lemma proof_of_magic_array_safety_wit_75 : magic_array_safety_wit_75.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_magic_array_safety_wit_75_split_goal_1.
  - Goal_apply proof_of_magic_array_safety_wit_75_split_goal_2.
Qed.

Lemma proof_of_magic_array_safety_wit_76_split_goal_1 : magic_array_safety_wit_76_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  clear PreH14 PreH17 PreH20 PreH22.
  assert (Hm2 : 0 <= m * m <= 1600000000).
  { split.
    - apply Z.mul_nonneg_nonneg; lia.
    - change (m * m <= 40000 * 40000).
      apply Z.mul_le_mono_nonneg; lia. }
  assert (Hm3 : 0 <= m * m * m <= 64000000000000).
  { split.
    - apply Z.mul_nonneg_nonneg; lia.
    - change (m * m * m <= 1600000000 * 40000).
      apply Z.mul_le_mono_nonneg; lia. }
  assert (Hfa : 0 <= Znth (c - 6 * gap - 1 - 2 * gap) f 0 <= 40000).
  { pose proof (PreH21 (c - 6 * gap - 1 - 2 * gap) ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hfb : 0 <= Znth (c - 6 * gap - 1) f 0 <= 40000).
  { pose proof (PreH21 (c - 6 * gap - 1) ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hfc : 0 <= Znth c f 0 <= 40000).
  { pose proof (PreH21 c ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hfd : 0 <= Znth (c + gap) f 0 <= 40000).
  { pose proof (PreH21 (c + gap) ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hcc : 0 <= Znth c cc 0 <= 64000000000000).
  { pose proof (PreH21 c ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hdd : 0 <= Znth (c + gap) dd 0 <= 64000000000000).
  { pose proof (PreH21 (c + gap) ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hleft : 0 <= left_pairs <= 1600000000) by lia.
  clear - Hfa Hfb Hfc Hfd Hcc Hdd Hleft.
  assert (Hab : 0 <= Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                         Znth (c - 6 * gap - 1) f 0 <= 1600000000).
  { split.
    - apply Z.mul_nonneg_nonneg; lia.
    - change (Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
              Znth (c - 6 * gap - 1) f 0 <= 40000 * 40000).
      apply Z.mul_le_mono_nonneg; lia. }
  assert (Hnew : 0 <= left_pairs +
                      Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                      Znth (c - 6 * gap - 1) f 0 <= 3200000000) by lia.
  assert (HCprod : 0 <= Znth (c + gap) f 0 *
                   (left_pairs + Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                                 Znth (c - 6 * gap - 1) f 0) <= 128000000000000).
  { split.
    - apply Z.mul_nonneg_nonneg; lia.
    - change (Znth (c + gap) f 0 *
              (left_pairs + Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                            Znth (c - 6 * gap - 1) f 0) <= 40000 * 3200000000).
      apply Z.mul_le_mono_nonneg; lia. }
  assert (HDprod : 0 <= Znth c f 0 *
                   (left_pairs + Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                                 Znth (c - 6 * gap - 1) f 0) <= 128000000000000).
  { split.
    - apply Z.mul_nonneg_nonneg; lia.
    - change (Znth c f 0 *
              (left_pairs + Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                            Znth (c - 6 * gap - 1) f 0) <= 40000 * 3200000000).
      apply Z.mul_le_mono_nonneg; lia. }
  lia.
Qed.

Lemma proof_of_magic_array_safety_wit_76_split_goal_2 : magic_array_safety_wit_76_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  clear PreH14 PreH17 PreH20 PreH22.
  assert (Hm2 : 0 <= m * m <= 1600000000).
  { split.
    - apply Z.mul_nonneg_nonneg; lia.
    - change (m * m <= 40000 * 40000).
      apply Z.mul_le_mono_nonneg; lia. }
  assert (Hm3 : 0 <= m * m * m <= 64000000000000).
  { split.
    - apply Z.mul_nonneg_nonneg; lia.
    - change (m * m * m <= 1600000000 * 40000).
      apply Z.mul_le_mono_nonneg; lia. }
  assert (Hfa : 0 <= Znth (c - 6 * gap - 1 - 2 * gap) f 0 <= 40000).
  { pose proof (PreH21 (c - 6 * gap - 1 - 2 * gap) ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hfb : 0 <= Znth (c - 6 * gap - 1) f 0 <= 40000).
  { pose proof (PreH21 (c - 6 * gap - 1) ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hfc : 0 <= Znth c f 0 <= 40000).
  { pose proof (PreH21 c ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hfd : 0 <= Znth (c + gap) f 0 <= 40000).
  { pose proof (PreH21 (c + gap) ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hcc : 0 <= Znth c cc 0 <= 64000000000000).
  { pose proof (PreH21 c ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hdd : 0 <= Znth (c + gap) dd 0 <= 64000000000000).
  { pose proof (PreH21 (c + gap) ltac:(lia)) as Hobs.
    decompose [and] Hobs; lia. }
  assert (Hleft : 0 <= left_pairs <= 1600000000) by lia.
  clear - Hfa Hfb Hfc Hfd Hcc Hdd Hleft.
  assert (Hab : 0 <= Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                         Znth (c - 6 * gap - 1) f 0 <= 1600000000).
  { split.
    - apply Z.mul_nonneg_nonneg; lia.
    - change (Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
              Znth (c - 6 * gap - 1) f 0 <= 40000 * 40000).
      apply Z.mul_le_mono_nonneg; lia. }
  assert (Hnew : 0 <= left_pairs +
                      Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                      Znth (c - 6 * gap - 1) f 0 <= 3200000000) by lia.
  assert (HCprod : 0 <= Znth (c + gap) f 0 *
                   (left_pairs + Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                                 Znth (c - 6 * gap - 1) f 0) <= 128000000000000).
  { split.
    - apply Z.mul_nonneg_nonneg; lia.
    - change (Znth (c + gap) f 0 *
              (left_pairs + Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                            Znth (c - 6 * gap - 1) f 0) <= 40000 * 3200000000).
      apply Z.mul_le_mono_nonneg; lia. }
  assert (HDprod : 0 <= Znth c f 0 *
                   (left_pairs + Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                                 Znth (c - 6 * gap - 1) f 0) <= 128000000000000).
  { split.
    - apply Z.mul_nonneg_nonneg; lia.
    - change (Znth c f 0 *
              (left_pairs + Znth (c - 6 * gap - 1 - 2 * gap) f 0 *
                            Znth (c - 6 * gap - 1) f 0) <= 40000 * 3200000000).
      apply Z.mul_le_mono_nonneg; lia. }
  lia.
Qed.

Lemma proof_of_magic_array_safety_wit_76 : magic_array_safety_wit_76.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_magic_array_safety_wit_76_split_goal_1.
  - Goal_apply proof_of_magic_array_safety_wit_76_split_goal_2.
Qed.

Lemma proof_of_magic_array_entail_wit_1_split_goal_1 : magic_array_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_magic_array_entail_wit_1 : magic_array_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_magic_array_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_magic_array_entail_wit_3 : magic_array_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Heq : value = n + 1) by lia.
  subst value.
  Exists f aa bb cc dd (n + 1) 0.
  split_pure_spatial.
  - rewrite (IntArray.undef_seg_empty frequency (n + 1)).
    rewrite (Int64Array.undef_seg_empty role_a (n + 1)).
    rewrite (Int64Array.undef_seg_empty role_b (n + 1)).
    rewrite (Int64Array.undef_seg_empty role_c (n + 1)).
    rewrite (Int64Array.undef_seg_empty role_d (n + 1)).
    change (IntArray.seg frequency 0 (n + 1) f)
      with (IntArray.full frequency (n + 1) f).
    change (Int64Array.seg role_a 0 (n + 1) aa)
      with (Int64Array.full role_a (n + 1) aa).
    change (Int64Array.seg role_b 0 (n + 1) bb)
      with (Int64Array.full role_b (n + 1) bb).
    change (Int64Array.seg role_c 0 (n + 1) cc)
      with (Int64Array.full role_c (n + 1) cc).
    change (Int64Array.seg role_d 0 (n + 1) dd)
      with (Int64Array.full role_d (n + 1) dd).
    normalize. sepcon_assoc_change. cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    intros z Hz.
    pose proof (PreH10 z ltac:(lia)) as Hzero.
    assert (Hsub : sublist 0 0 xs = (@nil Z)) by reflexivity.
    rewrite Hsub, magic_empty_multiplicity__initialization.
    intuition lia.
Qed.

Lemma proof_of_magic_array_entail_wit_4_split_goal_1 : magic_array_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(pose proof (PreH16 item ltac:(lia)) as Hrange; lia).
Qed.

Lemma proof_of_magic_array_entail_wit_4_split_goal_2 : magic_array_entail_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(pose proof (PreH16 item ltac:(lia)) as Hrange; lia).
Qed.

Lemma proof_of_magic_array_entail_wit_4 : magic_array_entail_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_magic_array_entail_wit_4_split_goal_1.
  - Goal_apply proof_of_magic_array_entail_wit_4_split_goal_2.
Qed.

Lemma proof_of_magic_array_entail_wit_5_split_goal_1 : magic_array_entail_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply magic_histogram_replace_step__histogram; try eassumption; try lia.
Qed.

Lemma proof_of_magic_array_entail_wit_5 : magic_array_entail_wit_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_magic_array_entail_wit_5_split_goal_1.
Qed.

Lemma proof_of_magic_array_entail_wit_6 : magic_array_entail_wit_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Heq : item = m) by lia. subst item.
  pose proof PreH9 as Hpre.
  unfold Pre in Hpre. destruct Hpre as [_ [_ [Hlen _]]].
  assert (Hsub : sublist 0 m xs = xs).
  { apply sublist_self. symmetry. exact Hlen. }
  assert (Hnum : forall z, 0 <= z <= n ->
    Znth z f 0 = ItemMultiplicity xs z /\ 0 <= Znth z f 0 /\
    Znth z f 0 <= m /\ 0 <= Znth z aa 0 /\
    Znth z aa 0 <= m * m * m /\ 0 <= Znth z bb 0 /\
    Znth z bb 0 <= m * m * m /\ 0 <= Znth z cc 0 /\
    Znth z cc 0 <= m * m * m /\ 0 <= Znth z dd 0 /\
    Znth z dd 0 <= m * m * m).
  { intros z Hz. pose proof (PreH11 z Hz) as Hzero.
    rewrite Hsub in Hzero. intuition nia. }
  assert (Htotals : MagicRoleTotals n xs aa bb cc dd 1 n 0).
  { apply magic_initial_totals__initialization.
    - intros i Hi. apply PreH10. rewrite <- Hlen. exact Hi.
    - intros z Hz. pose proof (PreH11 z ltac:(lia)) as Hzero. tauto. }
  Right.
  Exists f aa bb cc dd (n + 1) m 1.
  split_pure_spatial.
  - rewrite PreH6. sepcon_assoc_change. cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    intros z Hz. pose proof (Hnum z Hz). tauto.
Qed.

Lemma proof_of_magic_array_entail_wit_7_1_split_goal_1 : magic_array_entail_wit_7_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply magic_totals_b_start__gap_entry.
  - destruct PreH17 as [Hn [Hm [Hlen [Hvalues Hcounts]]]]. exact Hvalues.
  - exact PreH19.
Qed.

Lemma proof_of_magic_array_entail_wit_7_1_split_goal_2 : magic_array_entail_wit_7_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with |- context [MagicRightPairs ?xs ?g ?l ?h] =>
    replace l with h by lia;
    rewrite magic_right_pairs_empty__gap_entry; nia
  end.
Qed.

Lemma proof_of_magic_array_entail_wit_7_1_split_goal_3 : magic_array_entail_wit_7_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with |- context [MagicRightPairs ?xs ?g ?l ?h] =>
    replace l with h by lia;
    rewrite magic_right_pairs_empty__gap_entry; nia
  end.
Qed.

Lemma proof_of_magic_array_entail_wit_7_1_split_goal_4 : magic_array_entail_wit_7_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with |- context [MagicRightPairs ?xs ?g ?l ?h] =>
    replace l with h by lia;
    rewrite magic_right_pairs_empty__gap_entry; nia
  end.
Qed.

Lemma proof_of_magic_array_entail_wit_7_1_split_goal_5 : magic_array_entail_wit_7_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with |- context [MagicRightPairs ?xs ?g ?l ?h] =>
    replace l with h by lia;
    rewrite magic_right_pairs_empty__gap_entry; nia
  end.
Qed.

Lemma proof_of_magic_array_entail_wit_7_1_split_goal_6 : magic_array_entail_wit_7_1_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with |- context [MagicRightPairs ?xs ?g ?l ?h] =>
    replace l with h by lia;
    rewrite magic_right_pairs_empty__gap_entry; nia
  end.
Qed.

Lemma proof_of_magic_array_entail_wit_7_1_split_goal_7 : magic_array_entail_wit_7_1_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with |- context [MagicRightPairs ?xs ?g ?l ?h] =>
    replace l with h by lia;
    rewrite magic_right_pairs_empty__gap_entry; nia
  end.
Qed.

Lemma proof_of_magic_array_entail_wit_7_1 : magic_array_entail_wit_7_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_magic_array_entail_wit_7_1_split_goal_1.
  - Goal_apply proof_of_magic_array_entail_wit_7_1_split_goal_2.
  - Goal_apply proof_of_magic_array_entail_wit_7_1_split_goal_3.
  - Goal_apply proof_of_magic_array_entail_wit_7_1_split_goal_4.
  - Goal_apply proof_of_magic_array_entail_wit_7_1_split_goal_5.
  - Goal_apply proof_of_magic_array_entail_wit_7_1_split_goal_6.
  - Goal_apply proof_of_magic_array_entail_wit_7_1_split_goal_7.
Qed.

Lemma proof_of_magic_array_entail_wit_7_2_split_goal_1 : magic_array_entail_wit_7_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst gap.
  eapply magic_totals_b_start__gap_entry.
  - destruct PreH17 as [Hn [Hm [Hlen [Hvalues Hcounts]]]]. exact Hvalues.
  - exact PreH19.
Qed.

Lemma proof_of_magic_array_entail_wit_7_2_split_goal_2 : magic_array_entail_wit_7_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with |- context [MagicRightPairs ?xs ?g ?l ?h] =>
    replace l with h by lia;
    rewrite magic_right_pairs_empty__gap_entry; nia
  end.
Qed.

Lemma proof_of_magic_array_entail_wit_7_2_split_goal_3 : magic_array_entail_wit_7_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with |- context [MagicRightPairs ?xs ?g ?l ?h] =>
    replace l with h by lia;
    rewrite magic_right_pairs_empty__gap_entry; nia
  end.
Qed.

Lemma proof_of_magic_array_entail_wit_7_2_split_goal_4 : magic_array_entail_wit_7_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with |- context [MagicRightPairs ?xs ?g ?l ?h] =>
    replace l with h by lia;
    rewrite magic_right_pairs_empty__gap_entry; nia
  end.
Qed.

Lemma proof_of_magic_array_entail_wit_7_2_split_goal_5 : magic_array_entail_wit_7_2_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with |- context [MagicRightPairs ?xs ?g ?l ?h] =>
    replace l with h by lia;
    rewrite magic_right_pairs_empty__gap_entry; nia
  end.
Qed.

Lemma proof_of_magic_array_entail_wit_7_2_split_goal_6 : magic_array_entail_wit_7_2_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with |- context [MagicRightPairs ?xs ?g ?l ?h] =>
    replace l with h by lia;
    rewrite magic_right_pairs_empty__gap_entry; nia
  end.
Qed.

Lemma proof_of_magic_array_entail_wit_7_2_split_goal_7 : magic_array_entail_wit_7_2_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with |- context [MagicRightPairs ?xs ?g ?l ?h] =>
    replace l with h by lia;
    rewrite magic_right_pairs_empty__gap_entry; nia
  end.
Qed.

Lemma proof_of_magic_array_entail_wit_7_2 : magic_array_entail_wit_7_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_magic_array_entail_wit_7_2_split_goal_1.
  - Goal_apply proof_of_magic_array_entail_wit_7_2_split_goal_2.
  - Goal_apply proof_of_magic_array_entail_wit_7_2_split_goal_3.
  - Goal_apply proof_of_magic_array_entail_wit_7_2_split_goal_4.
  - Goal_apply proof_of_magic_array_entail_wit_7_2_split_goal_5.
  - Goal_apply proof_of_magic_array_entail_wit_7_2_split_goal_6.
  - Goal_apply proof_of_magic_array_entail_wit_7_2_split_goal_7.
Qed.

Lemma proof_of_magic_array_entail_wit_8_split_goal_1 : magic_array_entail_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hf : forall z, 0 <= z <= n ->
    Znth z f 0 = ItemMultiplicity xs z).
  { intros z Hz; specialize (PreH23 z Hz); tauto. }
  pose proof (magic_right_iteration__ab_update xs f gap b n
    right_pairs PreH14 ltac:(lia) PreH22 Hf) as Hpair.
  replace (b-1+6*gap+2) with (b+6*gap+1) in Hpair by lia.
  rewrite Hpair in PreH3, PreH4 |- *.
  rewrite (Hf b ltac:(lia)) in PreH3.
  rewrite (Hf (b-2*gap) ltac:(lia)) in PreH4.
  rewrite (Hf b ltac:(lia)), (Hf (b-2*gap) ltac:(lia)).
  pose proof PreH19 as Hpre.
  destruct Hpre as (_ & _ & _ & Hxs & _).
  apply magic_totals_ab_update__ab_update;
    [exact Hxs | exact PreH14 | lia | exact PreH3 | exact PreH4 | exact PreH24].
Qed.

Lemma proof_of_magic_array_entail_wit_8_split_goal_2 : magic_array_entail_wit_8_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (proof_of_magic_array_entail_wit_8_split_goal_1 xs n m f aa bb cc dd value item gap b right_pairs PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24) as Htotals.
  pose proof (PreH23 z H) as Hold.
  destruct (Z.eq_dec z 0) as [Hzero | Hpositive].
  - subst z. rewrite Zlength_replace_Znth in PreH3, PreH4.
    repeat rewrite Znth_replace_Znth_Diff by lia. tauto.
  - specialize (Htotals z ltac:(lia)).
    destruct Htotals as (Ha & Hb & Hc & Hd).
    rewrite Ha, Hb.
    pose proof (magic_prefix_count_bounds__refreshed_invariants xs m 0 z gap (b-1) 0 PreH5 ltac:(lia)) as Hfirst.
    pose proof (magic_prefix_count_bounds__refreshed_invariants xs m 1 z gap (b-1) 0 PreH5 ltac:(lia)) as Hsecond.
    tauto.
Qed.

Lemma proof_of_magic_array_entail_wit_8_split_goal_3 : magic_array_entail_wit_8_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (magic_right_pair_count__ab_update xs gap
    (b-1+6*gap+2) (n-gap+1)) as Hbound.
  rewrite PreH5 in Hbound; lia.
Qed.

Lemma proof_of_magic_array_entail_wit_8_split_goal_4 : magic_array_entail_wit_8_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  exact (proj1 (magic_right_pair_count__ab_update xs gap
    (b-1+6*gap+2) (n-gap+1))).
Qed.

Lemma proof_of_magic_array_entail_wit_8_split_goal_5 : magic_array_entail_wit_8_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply magic_right_iteration__ab_update;
    [exact PreH14 | lia | exact PreH22 |].
  intros z Hz; specialize (PreH23 z Hz); tauto.
Qed.

Lemma proof_of_magic_array_entail_wit_8_split_goal_6 : magic_array_entail_wit_8_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply magic_right_iteration__ab_update;
    [exact PreH14 | lia | exact PreH22 |].
  intros z Hz; specialize (PreH23 z Hz); tauto.
Qed.

Lemma proof_of_magic_array_entail_wit_8_split_goal_7 : magic_array_entail_wit_8_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply magic_right_iteration__ab_update;
    [exact PreH14 | lia | exact PreH22 |].
  intros z Hz; specialize (PreH23 z Hz); tauto.
Qed.

Lemma proof_of_magic_array_entail_wit_8_split_goal_8 : magic_array_entail_wit_8_split_goal_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply magic_right_iteration__ab_update;
    [exact PreH14 | lia | exact PreH22 |].
  intros z Hz; specialize (PreH23 z Hz); tauto.
Qed.

Lemma proof_of_magic_array_entail_wit_8 : magic_array_entail_wit_8.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_magic_array_entail_wit_8_split_goal_1.
  - Goal_apply proof_of_magic_array_entail_wit_8_split_goal_2.
  - Goal_apply proof_of_magic_array_entail_wit_8_split_goal_3.
  - Goal_apply proof_of_magic_array_entail_wit_8_split_goal_4.
  - Goal_apply proof_of_magic_array_entail_wit_8_split_goal_5.
  - Goal_apply proof_of_magic_array_entail_wit_8_split_goal_6.
  - Goal_apply proof_of_magic_array_entail_wit_8_split_goal_7.
  - Goal_apply proof_of_magic_array_entail_wit_8_split_goal_8.
Qed.

Lemma proof_of_magic_array_entail_wit_9_split_goal_1 : magic_array_entail_wit_9_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace b with (2*gap) in PreH24 by lia.
  eapply magic_totals_c_start__phase_advance.
  - unfold Pre in PreH19. tauto.
  - exact PreH24.
Qed.

Lemma proof_of_magic_array_entail_wit_9_split_goal_2 : magic_array_entail_wit_9_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite magic_left_pairs_empty__phase_advance. nia.
Qed.

Lemma proof_of_magic_array_entail_wit_9_split_goal_3 : magic_array_entail_wit_9_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite magic_left_pairs_empty__phase_advance. lia.
Qed.

Lemma proof_of_magic_array_entail_wit_9_split_goal_4 : magic_array_entail_wit_9_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (8*gap+2) with (b+6*gap+2) by lia. lia.
Qed.

Lemma proof_of_magic_array_entail_wit_9_split_goal_5 : magic_array_entail_wit_9_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (8*gap+2) with (b+6*gap+2) by lia. lia.
Qed.

Lemma proof_of_magic_array_entail_wit_9_split_goal_6 : magic_array_entail_wit_9_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite magic_left_pairs_empty__phase_advance. reflexivity.
Qed.

Lemma proof_of_magic_array_entail_wit_9_split_goal_7 : magic_array_entail_wit_9_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (8*gap+2) with (b+6*gap+2) by lia. exact PreH22.
Qed.

Lemma proof_of_magic_array_entail_wit_9_split_goal_8 : magic_array_entail_wit_9_split_goal_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (8*gap+2) with (b+6*gap+2) by lia. exact PreH22.
Qed.

Lemma proof_of_magic_array_entail_wit_9_split_goal_9 : magic_array_entail_wit_9_split_goal_9.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite magic_left_pairs_empty__phase_advance. reflexivity.
Qed.

Lemma proof_of_magic_array_entail_wit_9_split_goal_10 : magic_array_entail_wit_9_split_goal_10.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite magic_left_pairs_empty__phase_advance. reflexivity.
Qed.

Lemma proof_of_magic_array_entail_wit_9_split_goal_11 : magic_array_entail_wit_9_split_goal_11.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (8*gap+2) with (b+6*gap+2) by lia. exact PreH22.
Qed.

Lemma proof_of_magic_array_entail_wit_9_split_goal_12 : magic_array_entail_wit_9_split_goal_12.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite magic_left_pairs_empty__phase_advance. reflexivity.
Qed.

Lemma proof_of_magic_array_entail_wit_9 : magic_array_entail_wit_9.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_magic_array_entail_wit_9_split_goal_1.
  - Goal_apply proof_of_magic_array_entail_wit_9_split_goal_2.
  - Goal_apply proof_of_magic_array_entail_wit_9_split_goal_3.
  - Goal_apply proof_of_magic_array_entail_wit_9_split_goal_4.
  - Goal_apply proof_of_magic_array_entail_wit_9_split_goal_5.
  - Goal_apply proof_of_magic_array_entail_wit_9_split_goal_6.
  - Goal_apply proof_of_magic_array_entail_wit_9_split_goal_7.
  - Goal_apply proof_of_magic_array_entail_wit_9_split_goal_8.
  - Goal_apply proof_of_magic_array_entail_wit_9_split_goal_9.
  - Goal_apply proof_of_magic_array_entail_wit_9_split_goal_10.
  - Goal_apply proof_of_magic_array_entail_wit_9_split_goal_11.
  - Goal_apply proof_of_magic_array_entail_wit_9_split_goal_12.
Qed.

Lemma proof_of_magic_array_entail_wit_10_split_goal_1 : magic_array_entail_wit_10_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (HF : forall z, 0 <= z <= n -> Znth z f 0 = ItemMultiplicity xs z).
  { intros z Hz. pose proof (PreH27 z Hz). tauto. }
  pose proof (magic_left_observed_step__cd_update xs n f gap c left_pairs
    PreH14 PreH18 PreH7 HF PreH26) as HK.
  replace ((c+1)-6*gap-1) with (c-6*gap) in HK by lia.
  pose proof (HF c ltac:(lia)) as FC.
  pose proof (HF (c+gap) ltac:(lia)) as FD.
  rewrite HK in PreH3, PreH4 |- *.
  rewrite FD in PreH3. rewrite FC in PreH4.
  rewrite FC, FD.
  eapply magic_totals_cd_update__cd_update.
  - exact PreH20.
  - exact PreH14.
  - exact PreH18.
  - exact PreH7.
  - exact PreH28.
  - exact PreH3.
  - exact PreH4.
Qed.

Lemma proof_of_magic_array_entail_wit_10_split_goal_2 : magic_array_entail_wit_10_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (proof_of_magic_array_entail_wit_10_split_goal_1 xs n m f aa bb cc dd value item gap b c right_pairs left_pairs PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28) as Htotals.
  pose proof (PreH27 z H) as Hold.
  destruct (Z.eq_dec z 0) as [Hzero | Hpositive].
  - subst z. rewrite Zlength_replace_Znth in PreH3, PreH4.
    repeat rewrite Znth_replace_Znth_Diff by lia. tauto.
  - specialize (Htotals z ltac:(lia)).
    destruct Htotals as (Ha & Hb & Hc & Hd).
    rewrite Hc, Hd.
    pose proof (magic_prefix_count_bounds__refreshed_invariants xs m 2 z gap (2*gap) (c+1) PreH5 ltac:(lia)) as Hfirst.
    pose proof (magic_prefix_count_bounds__refreshed_invariants xs m 3 z gap (2*gap) (c+1) PreH5 ltac:(lia)) as Hsecond.
    tauto.
Qed.

Lemma proof_of_magic_array_entail_wit_10_split_goal_3 : magic_array_entail_wit_10_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  exact (proj2 (magic_left_pair_bounds__cd_update xs gap (2*gap+1)
    ((c+1)-6*gap-1) m PreH5 ltac:(lia))).
Qed.

Lemma proof_of_magic_array_entail_wit_10_split_goal_4 : magic_array_entail_wit_10_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  exact (proj1 (magic_left_pair_bounds__cd_update xs gap (2*gap+1)
    ((c+1)-6*gap-1) m PreH5 ltac:(lia))).
Qed.

Lemma proof_of_magic_array_entail_wit_10_split_goal_5 : magic_array_entail_wit_10_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply (magic_left_observed_step__cd_update xs n f gap c left_pairs
    PreH14 PreH18 PreH7).
  - intros z Hz. pose proof (PreH27 z Hz). tauto.
  - exact PreH26.
Qed.

Lemma proof_of_magic_array_entail_wit_10_split_goal_6 : magic_array_entail_wit_10_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply (magic_left_observed_step__cd_update xs n f gap c left_pairs
    PreH14 PreH18 PreH7).
  - intros z Hz. pose proof (PreH27 z Hz). tauto.
  - exact PreH26.
Qed.

Lemma proof_of_magic_array_entail_wit_10_split_goal_7 : magic_array_entail_wit_10_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply (magic_left_observed_step__cd_update xs n f gap c left_pairs
    PreH14 PreH18 PreH7).
  - intros z Hz. pose proof (PreH27 z Hz). tauto.
  - exact PreH26.
Qed.

Lemma proof_of_magic_array_entail_wit_10_split_goal_8 : magic_array_entail_wit_10_split_goal_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply (magic_left_observed_step__cd_update xs n f gap c left_pairs
    PreH14 PreH18 PreH7).
  - intros z Hz. pose proof (PreH27 z Hz). tauto.
  - exact PreH26.
Qed.

Lemma proof_of_magic_array_entail_wit_10 : magic_array_entail_wit_10.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_magic_array_entail_wit_10_split_goal_1.
  - Goal_apply proof_of_magic_array_entail_wit_10_split_goal_2.
  - Goal_apply proof_of_magic_array_entail_wit_10_split_goal_3.
  - Goal_apply proof_of_magic_array_entail_wit_10_split_goal_4.
  - Goal_apply proof_of_magic_array_entail_wit_10_split_goal_5.
  - Goal_apply proof_of_magic_array_entail_wit_10_split_goal_6.
  - Goal_apply proof_of_magic_array_entail_wit_10_split_goal_7.
  - Goal_apply proof_of_magic_array_entail_wit_10_split_goal_8.
Qed.

Lemma proof_of_magic_array_entail_wit_11 : magic_array_entail_wit_11.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Left.
  Exists f aa bb cc dd value item (gap+1).
  split_pure_spatial.
  - sepcon_assoc_change. cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    replace c with (n-gap+1) in PreH22 by lia.
    eapply magic_totals_gap_advance__phase_advance.
    + unfold Pre in PreH14. tauto.
    + exact PreH22.
Qed.

Lemma proof_of_magic_array_return_wit_1_split_goal_1 : magic_array_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply magic_totals_imply_spec__final_result; eassumption.
Qed.

Lemma proof_of_magic_array_return_wit_1 : magic_array_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_magic_array_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_magic_array_return_wit_2_split_goal_1 : magic_array_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply magic_totals_imply_spec__final_result; eassumption.
Qed.

Lemma proof_of_magic_array_return_wit_2 : magic_array_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_magic_array_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_magic_array_entail_wit_2_split_goal_1 : magic_array_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_app, Zlength_cons, Zlength_nil in PreH1, PreH2, PreH3, PreH4, PreH5.
  destruct (Z.eq_dec z value) as [Heq | Hneq].
  - subst z. repeat rewrite app_Znth2 by lia.
    repeat match goal with |- context [value - Zlength ?l] =>
      replace (value - Zlength l) with 0 by lia end.
    repeat split; reflexivity.
  - repeat rewrite app_Znth1 by lia. apply PreH16. lia.
Qed.

Lemma proof_of_magic_array_entail_wit_2 : magic_array_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_magic_array_entail_wit_2_split_goal_1.
Qed.
