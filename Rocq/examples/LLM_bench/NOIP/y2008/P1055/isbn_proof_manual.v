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
From SimpleC.EE.LLM_bench.NOIP.y2008.P1055 Require Import isbn_goal.
From SimpleC.EE.LLM_bench.NOIP.y2008.P1055 Require Import isbn_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2008.P1055.isbn_lib.
Local Open Scope sac.

Lemma proof_of_isbn_correct_safety_wit_1_split_goal_1 : isbn_correct_safety_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH2 0 ltac:(lia)) as H0.
  pose proof (PreH2 2 ltac:(lia)) as H2.
  pose proof (PreH2 3 ltac:(lia)) as H3.
  pose proof (PreH2 4 ltac:(lia)) as H4.
  pose proof (PreH2 6 ltac:(lia)) as H6.
  pose proof (PreH2 7 ltac:(lia)) as H7.
  pose proof (PreH2 8 ltac:(lia)) as H8.
  pose proof (PreH2 9 ltac:(lia)) as H9.
  pose proof (PreH2 10 ltac:(lia)) as H10.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_1_split_goal_2 : isbn_correct_safety_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH2 0 ltac:(lia)) as H0.
  pose proof (PreH2 2 ltac:(lia)) as H2.
  pose proof (PreH2 3 ltac:(lia)) as H3.
  pose proof (PreH2 4 ltac:(lia)) as H4.
  pose proof (PreH2 6 ltac:(lia)) as H6.
  pose proof (PreH2 7 ltac:(lia)) as H7.
  pose proof (PreH2 8 ltac:(lia)) as H8.
  pose proof (PreH2 9 ltac:(lia)) as H9.
  pose proof (PreH2 10 ltac:(lia)) as H10.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_1 : isbn_correct_safety_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_isbn_correct_safety_wit_1_split_goal_1.
  - Goal_apply proof_of_isbn_correct_safety_wit_1_split_goal_2.
Qed.

Lemma proof_of_isbn_correct_safety_wit_2_split_goal_1 : isbn_correct_safety_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH2 10 ltac:(lia)) as H10.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_2_split_goal_2 : isbn_correct_safety_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH2 10 ltac:(lia)) as H10.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_2 : isbn_correct_safety_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_isbn_correct_safety_wit_2_split_goal_1.
  - Goal_apply proof_of_isbn_correct_safety_wit_2_split_goal_2.
Qed.

Lemma proof_of_isbn_correct_safety_wit_3_split_goal_1 : isbn_correct_safety_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH2 10 ltac:(lia)) as H10.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_3_split_goal_2 : isbn_correct_safety_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH2 10 ltac:(lia)) as H10.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_3 : isbn_correct_safety_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_isbn_correct_safety_wit_3_split_goal_1.
  - Goal_apply proof_of_isbn_correct_safety_wit_3_split_goal_2.
Qed.

Lemma proof_of_isbn_correct_safety_wit_4_split_goal_1 : isbn_correct_safety_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH2 0 ltac:(lia)) as H0.
  pose proof (PreH2 2 ltac:(lia)) as H2.
  pose proof (PreH2 3 ltac:(lia)) as H3.
  pose proof (PreH2 4 ltac:(lia)) as H4.
  pose proof (PreH2 6 ltac:(lia)) as H6.
  pose proof (PreH2 7 ltac:(lia)) as H7.
  pose proof (PreH2 8 ltac:(lia)) as H8.
  pose proof (PreH2 9 ltac:(lia)) as H9.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_4_split_goal_2 : isbn_correct_safety_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH2 0 ltac:(lia)) as H0.
  pose proof (PreH2 2 ltac:(lia)) as H2.
  pose proof (PreH2 3 ltac:(lia)) as H3.
  pose proof (PreH2 4 ltac:(lia)) as H4.
  pose proof (PreH2 6 ltac:(lia)) as H6.
  pose proof (PreH2 7 ltac:(lia)) as H7.
  pose proof (PreH2 8 ltac:(lia)) as H8.
  pose proof (PreH2 9 ltac:(lia)) as H9.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_4 : isbn_correct_safety_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_isbn_correct_safety_wit_4_split_goal_1.
  - Goal_apply proof_of_isbn_correct_safety_wit_4_split_goal_2.
Qed.

Lemma proof_of_isbn_correct_safety_wit_5_split_goal_1 : isbn_correct_safety_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH2 9 ltac:(lia)) as H9.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_5_split_goal_2 : isbn_correct_safety_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH2 9 ltac:(lia)) as H9.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_5 : isbn_correct_safety_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_isbn_correct_safety_wit_5_split_goal_1.
  - Goal_apply proof_of_isbn_correct_safety_wit_5_split_goal_2.
Qed.

Lemma proof_of_isbn_correct_safety_wit_6_split_goal_1 : isbn_correct_safety_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hd9 : 48 <= Znth 9 l 0 <= 57) by (apply PreH2; lia).
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_6_split_goal_2 : isbn_correct_safety_wit_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hd9 : 48 <= Znth 9 l 0 <= 57) by (apply PreH2; lia).
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_6 : isbn_correct_safety_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_isbn_correct_safety_wit_6_split_goal_1.
  - Goal_apply proof_of_isbn_correct_safety_wit_6_split_goal_2.
Qed.

Lemma proof_of_isbn_correct_safety_wit_7_split_goal_1 : isbn_correct_safety_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hd0 : 48 <= Znth 0 l 0 <= 57) by (apply PreH2; lia).
  assert (Hd2 : 48 <= Znth 2 l 0 <= 57) by (apply PreH2; lia).
  assert (Hd3 : 48 <= Znth 3 l 0 <= 57) by (apply PreH2; lia).
  assert (Hd4 : 48 <= Znth 4 l 0 <= 57) by (apply PreH2; lia).
  assert (Hd6 : 48 <= Znth 6 l 0 <= 57) by (apply PreH2; lia).
  assert (Hd7 : 48 <= Znth 7 l 0 <= 57) by (apply PreH2; lia).
  assert (Hd8 : 48 <= Znth 8 l 0 <= 57) by (apply PreH2; lia).
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_7_split_goal_2 : isbn_correct_safety_wit_7_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hd0 : 48 <= Znth 0 l 0 <= 57) by (apply PreH2; lia).
  assert (Hd2 : 48 <= Znth 2 l 0 <= 57) by (apply PreH2; lia).
  assert (Hd3 : 48 <= Znth 3 l 0 <= 57) by (apply PreH2; lia).
  assert (Hd4 : 48 <= Znth 4 l 0 <= 57) by (apply PreH2; lia).
  assert (Hd6 : 48 <= Znth 6 l 0 <= 57) by (apply PreH2; lia).
  assert (Hd7 : 48 <= Znth 7 l 0 <= 57) by (apply PreH2; lia).
  assert (Hd8 : 48 <= Znth 8 l 0 <= 57) by (apply PreH2; lia).
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_7 : isbn_correct_safety_wit_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_isbn_correct_safety_wit_7_split_goal_1.
  - Goal_apply proof_of_isbn_correct_safety_wit_7_split_goal_2.
Qed.

Lemma proof_of_isbn_correct_safety_wit_8_split_goal_1 : isbn_correct_safety_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hd8 : 48 <= Znth 8 l 0 <= 57) by (apply PreH2; lia).
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_8_split_goal_2 : isbn_correct_safety_wit_8_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hd8 : 48 <= Znth 8 l 0 <= 57) by (apply PreH2; lia).
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_8 : isbn_correct_safety_wit_8.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_isbn_correct_safety_wit_8_split_goal_1.
  - Goal_apply proof_of_isbn_correct_safety_wit_8_split_goal_2.
Qed.

Lemma proof_of_isbn_correct_safety_wit_9_split_goal_1 : isbn_correct_safety_wit_9_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hd8 : 48 <= Znth 8 l 0 <= 57) by (apply PreH2; lia).
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_9_split_goal_2 : isbn_correct_safety_wit_9_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hd8 : 48 <= Znth 8 l 0 <= 57) by (apply PreH2; lia).
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_9 : isbn_correct_safety_wit_9.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_isbn_correct_safety_wit_9_split_goal_1.
  - Goal_apply proof_of_isbn_correct_safety_wit_9_split_goal_2.
Qed.

Lemma proof_of_isbn_correct_safety_wit_10_split_goal_1 : isbn_correct_safety_wit_10_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hd0 : 48 <= Znth 0 l 0 <= 57) by (apply PreH2; lia).
  assert (Hd2 : 48 <= Znth 2 l 0 <= 57) by (apply PreH2; lia).
  assert (Hd3 : 48 <= Znth 3 l 0 <= 57) by (apply PreH2; lia).
  assert (Hd4 : 48 <= Znth 4 l 0 <= 57) by (apply PreH2; lia).
  assert (Hd6 : 48 <= Znth 6 l 0 <= 57) by (apply PreH2; lia).
  assert (Hd7 : 48 <= Znth 7 l 0 <= 57) by (apply PreH2; lia).
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_10_split_goal_2 : isbn_correct_safety_wit_10_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hd0 : 48 <= Znth 0 l 0 <= 57) by (apply PreH2; lia).
  assert (Hd2 : 48 <= Znth 2 l 0 <= 57) by (apply PreH2; lia).
  assert (Hd3 : 48 <= Znth 3 l 0 <= 57) by (apply PreH2; lia).
  assert (Hd4 : 48 <= Znth 4 l 0 <= 57) by (apply PreH2; lia).
  assert (Hd6 : 48 <= Znth 6 l 0 <= 57) by (apply PreH2; lia).
  assert (Hd7 : 48 <= Znth 7 l 0 <= 57) by (apply PreH2; lia).
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_10 : isbn_correct_safety_wit_10.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_isbn_correct_safety_wit_10_split_goal_1.
  - Goal_apply proof_of_isbn_correct_safety_wit_10_split_goal_2.
Qed.

Lemma proof_of_isbn_correct_safety_wit_11_split_goal_1 : isbn_correct_safety_wit_11_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hidx7 : ((0 <= 7 /\ 7 < 11) /\ 7 <> 1) /\ 7 <> 5) by lia.
  pose proof (PreH2 7 Hidx7) as Hdigit7.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_11_split_goal_2 : isbn_correct_safety_wit_11_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hidx7 : ((0 <= 7 /\ 7 < 11) /\ 7 <> 1) /\ 7 <> 5) by lia.
  pose proof (PreH2 7 Hidx7) as Hdigit7.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_11 : isbn_correct_safety_wit_11.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_isbn_correct_safety_wit_11_split_goal_1.
  - Goal_apply proof_of_isbn_correct_safety_wit_11_split_goal_2.
Qed.

Lemma proof_of_isbn_correct_safety_wit_12_split_goal_1 : isbn_correct_safety_wit_12_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hidx7 : ((0 <= 7 /\ 7 < 11) /\ 7 <> 1) /\ 7 <> 5) by lia.
  pose proof (PreH2 7 Hidx7) as Hdigit7.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_12_split_goal_2 : isbn_correct_safety_wit_12_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hidx7 : ((0 <= 7 /\ 7 < 11) /\ 7 <> 1) /\ 7 <> 5) by lia.
  pose proof (PreH2 7 Hidx7) as Hdigit7.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_12 : isbn_correct_safety_wit_12.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_isbn_correct_safety_wit_12_split_goal_1.
  - Goal_apply proof_of_isbn_correct_safety_wit_12_split_goal_2.
Qed.

Lemma proof_of_isbn_correct_safety_wit_13_split_goal_1 : isbn_correct_safety_wit_13_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hidx0 : ((0 <= 0 /\ 0 < 11) /\ 0 <> 1) /\ 0 <> 5) by lia.
  pose proof (PreH2 0 Hidx0) as Hdigit0.
  assert (Hidx2 : ((0 <= 2 /\ 2 < 11) /\ 2 <> 1) /\ 2 <> 5) by lia.
  pose proof (PreH2 2 Hidx2) as Hdigit2.
  assert (Hidx3 : ((0 <= 3 /\ 3 < 11) /\ 3 <> 1) /\ 3 <> 5) by lia.
  pose proof (PreH2 3 Hidx3) as Hdigit3.
  assert (Hidx4 : ((0 <= 4 /\ 4 < 11) /\ 4 <> 1) /\ 4 <> 5) by lia.
  pose proof (PreH2 4 Hidx4) as Hdigit4.
  assert (Hidx6 : ((0 <= 6 /\ 6 < 11) /\ 6 <> 1) /\ 6 <> 5) by lia.
  pose proof (PreH2 6 Hidx6) as Hdigit6.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_13_split_goal_2 : isbn_correct_safety_wit_13_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hidx0 : ((0 <= 0 /\ 0 < 11) /\ 0 <> 1) /\ 0 <> 5) by lia.
  pose proof (PreH2 0 Hidx0) as Hdigit0.
  assert (Hidx2 : ((0 <= 2 /\ 2 < 11) /\ 2 <> 1) /\ 2 <> 5) by lia.
  pose proof (PreH2 2 Hidx2) as Hdigit2.
  assert (Hidx3 : ((0 <= 3 /\ 3 < 11) /\ 3 <> 1) /\ 3 <> 5) by lia.
  pose proof (PreH2 3 Hidx3) as Hdigit3.
  assert (Hidx4 : ((0 <= 4 /\ 4 < 11) /\ 4 <> 1) /\ 4 <> 5) by lia.
  pose proof (PreH2 4 Hidx4) as Hdigit4.
  assert (Hidx6 : ((0 <= 6 /\ 6 < 11) /\ 6 <> 1) /\ 6 <> 5) by lia.
  pose proof (PreH2 6 Hidx6) as Hdigit6.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_13 : isbn_correct_safety_wit_13.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_isbn_correct_safety_wit_13_split_goal_1.
  - Goal_apply proof_of_isbn_correct_safety_wit_13_split_goal_2.
Qed.

Lemma proof_of_isbn_correct_safety_wit_14_split_goal_1 : isbn_correct_safety_wit_14_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hidx6 : ((0 <= 6 /\ 6 < 11) /\ 6 <> 1) /\ 6 <> 5) by lia.
  pose proof (PreH2 6 Hidx6) as Hdigit6.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_14_split_goal_2 : isbn_correct_safety_wit_14_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hidx6 : ((0 <= 6 /\ 6 < 11) /\ 6 <> 1) /\ 6 <> 5) by lia.
  pose proof (PreH2 6 Hidx6) as Hdigit6.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_14 : isbn_correct_safety_wit_14.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_isbn_correct_safety_wit_14_split_goal_1.
  - Goal_apply proof_of_isbn_correct_safety_wit_14_split_goal_2.
Qed.

Lemma proof_of_isbn_correct_safety_wit_15_split_goal_1 : isbn_correct_safety_wit_15_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hidx6 : ((0 <= 6 /\ 6 < 11) /\ 6 <> 1) /\ 6 <> 5) by lia.
  pose proof (PreH2 6 Hidx6) as Hdigit6.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_15_split_goal_2 : isbn_correct_safety_wit_15_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hidx6 : ((0 <= 6 /\ 6 < 11) /\ 6 <> 1) /\ 6 <> 5) by lia.
  pose proof (PreH2 6 Hidx6) as Hdigit6.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_15 : isbn_correct_safety_wit_15.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_isbn_correct_safety_wit_15_split_goal_1.
  - Goal_apply proof_of_isbn_correct_safety_wit_15_split_goal_2.
Qed.

Lemma proof_of_isbn_correct_safety_wit_16_split_goal_1 : isbn_correct_safety_wit_16_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  match goal with
  | Hdigits : forall i : Z, _ -> _ |- _ =>
      pose proof (Hdigits 0 ltac:(lia)) as Hdigit0;
      pose proof (Hdigits 2 ltac:(lia)) as Hdigit2;
      pose proof (Hdigits 3 ltac:(lia)) as Hdigit3;
      pose proof (Hdigits 4 ltac:(lia)) as Hdigit4
  end.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_16_split_goal_2 : isbn_correct_safety_wit_16_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  match goal with
  | Hdigits : forall i : Z, _ -> _ |- _ =>
      pose proof (Hdigits 0 ltac:(lia)) as Hdigit0;
      pose proof (Hdigits 2 ltac:(lia)) as Hdigit2;
      pose proof (Hdigits 3 ltac:(lia)) as Hdigit3;
      pose proof (Hdigits 4 ltac:(lia)) as Hdigit4
  end.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_16 : isbn_correct_safety_wit_16.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_isbn_correct_safety_wit_16_split_goal_1.
  - Goal_apply proof_of_isbn_correct_safety_wit_16_split_goal_2.
Qed.

Lemma proof_of_isbn_correct_safety_wit_17_split_goal_1 : isbn_correct_safety_wit_17_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  match goal with
  | Hdigits : forall i : Z, _ -> _ |- _ =>
      pose proof (Hdigits 4 ltac:(lia)) as Hdigit4
  end.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_17_split_goal_2 : isbn_correct_safety_wit_17_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  match goal with
  | Hdigits : forall i : Z, _ -> _ |- _ =>
      pose proof (Hdigits 4 ltac:(lia)) as Hdigit4
  end.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_17 : isbn_correct_safety_wit_17.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_isbn_correct_safety_wit_17_split_goal_1.
  - Goal_apply proof_of_isbn_correct_safety_wit_17_split_goal_2.
Qed.

Lemma proof_of_isbn_correct_safety_wit_18_split_goal_1 : isbn_correct_safety_wit_18_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  match goal with
  | Hdigits : forall i : Z, _ -> _ |- _ =>
      pose proof (Hdigits 4 ltac:(lia)) as Hdigit4
  end.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_18_split_goal_2 : isbn_correct_safety_wit_18_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  match goal with
  | Hdigits : forall i : Z, _ -> _ |- _ =>
      pose proof (Hdigits 4 ltac:(lia)) as Hdigit4
  end.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_18 : isbn_correct_safety_wit_18.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_isbn_correct_safety_wit_18_split_goal_1.
  - Goal_apply proof_of_isbn_correct_safety_wit_18_split_goal_2.
Qed.

Lemma proof_of_isbn_correct_safety_wit_19_split_goal_1 : isbn_correct_safety_wit_19_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  match goal with
  | Hdigits : forall i : Z, _ -> _ |- _ =>
      pose proof (Hdigits 0 ltac:(lia)) as Hdigit0;
      pose proof (Hdigits 2 ltac:(lia)) as Hdigit2;
      pose proof (Hdigits 3 ltac:(lia)) as Hdigit3
  end.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_19_split_goal_2 : isbn_correct_safety_wit_19_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  match goal with
  | Hdigits : forall i : Z, _ -> _ |- _ =>
      pose proof (Hdigits 0 ltac:(lia)) as Hdigit0;
      pose proof (Hdigits 2 ltac:(lia)) as Hdigit2;
      pose proof (Hdigits 3 ltac:(lia)) as Hdigit3
  end.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_19 : isbn_correct_safety_wit_19.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_isbn_correct_safety_wit_19_split_goal_1.
  - Goal_apply proof_of_isbn_correct_safety_wit_19_split_goal_2.
Qed.

Lemma proof_of_isbn_correct_safety_wit_20_split_goal_1 : isbn_correct_safety_wit_20_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  match goal with
  | Hdigits : forall i : Z, _ -> _ |- _ =>
      pose proof (Hdigits 3 ltac:(lia)) as Hdigit3
  end.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_20_split_goal_2 : isbn_correct_safety_wit_20_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  match goal with
  | Hdigits : forall i : Z, _ -> _ |- _ =>
      pose proof (Hdigits 3 ltac:(lia)) as Hdigit3
  end.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_20 : isbn_correct_safety_wit_20.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_isbn_correct_safety_wit_20_split_goal_1.
  - Goal_apply proof_of_isbn_correct_safety_wit_20_split_goal_2.
Qed.

Lemma proof_of_isbn_correct_safety_wit_21_split_goal_1 : isbn_correct_safety_wit_21_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH2 0 ltac:(lia)) as D0.
  pose proof (PreH2 2 ltac:(lia)) as D2.
  pose proof (PreH2 3 ltac:(lia)) as D3.
  pose proof (PreH2 4 ltac:(lia)) as D4.
  pose proof (PreH2 6 ltac:(lia)) as D6.
  pose proof (PreH2 7 ltac:(lia)) as D7.
  pose proof (PreH2 8 ltac:(lia)) as D8.
  pose proof (PreH2 9 ltac:(lia)) as D9.
  pose proof (PreH2 10 ltac:(lia)) as D10.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_21_split_goal_2 : isbn_correct_safety_wit_21_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH2 0 ltac:(lia)) as D0.
  pose proof (PreH2 2 ltac:(lia)) as D2.
  pose proof (PreH2 3 ltac:(lia)) as D3.
  pose proof (PreH2 4 ltac:(lia)) as D4.
  pose proof (PreH2 6 ltac:(lia)) as D6.
  pose proof (PreH2 7 ltac:(lia)) as D7.
  pose proof (PreH2 8 ltac:(lia)) as D8.
  pose proof (PreH2 9 ltac:(lia)) as D9.
  pose proof (PreH2 10 ltac:(lia)) as D10.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_21 : isbn_correct_safety_wit_21.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_isbn_correct_safety_wit_21_split_goal_1.
  - Goal_apply proof_of_isbn_correct_safety_wit_21_split_goal_2.
Qed.

Lemma proof_of_isbn_correct_safety_wit_22_split_goal_1 : isbn_correct_safety_wit_22_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH2 0 ltac:(lia)) as D0.
  pose proof (PreH2 2 ltac:(lia)) as D2.
  pose proof (PreH2 3 ltac:(lia)) as D3.
  pose proof (PreH2 4 ltac:(lia)) as D4.
  pose proof (PreH2 6 ltac:(lia)) as D6.
  pose proof (PreH2 7 ltac:(lia)) as D7.
  pose proof (PreH2 8 ltac:(lia)) as D8.
  pose proof (PreH2 9 ltac:(lia)) as D9.
  pose proof (PreH2 10 ltac:(lia)) as D10.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_22_split_goal_2 : isbn_correct_safety_wit_22_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH2 0 ltac:(lia)) as D0.
  pose proof (PreH2 2 ltac:(lia)) as D2.
  pose proof (PreH2 3 ltac:(lia)) as D3.
  pose proof (PreH2 4 ltac:(lia)) as D4.
  pose proof (PreH2 6 ltac:(lia)) as D6.
  pose proof (PreH2 7 ltac:(lia)) as D7.
  pose proof (PreH2 8 ltac:(lia)) as D8.
  pose proof (PreH2 9 ltac:(lia)) as D9.
  pose proof (PreH2 10 ltac:(lia)) as D10.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_22 : isbn_correct_safety_wit_22.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_isbn_correct_safety_wit_22_split_goal_1.
  - Goal_apply proof_of_isbn_correct_safety_wit_22_split_goal_2.
Qed.

Lemma proof_of_isbn_correct_safety_wit_23_split_goal_1 : isbn_correct_safety_wit_23_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH2 0 ltac:(lia)) as D0.
  pose proof (PreH2 2 ltac:(lia)) as D2.
  pose proof (PreH2 3 ltac:(lia)) as D3.
  pose proof (PreH2 4 ltac:(lia)) as D4.
  pose proof (PreH2 6 ltac:(lia)) as D6.
  pose proof (PreH2 7 ltac:(lia)) as D7.
  pose proof (PreH2 8 ltac:(lia)) as D8.
  pose proof (PreH2 9 ltac:(lia)) as D9.
  pose proof (PreH2 10 ltac:(lia)) as D10.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_23_split_goal_2 : isbn_correct_safety_wit_23_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH2 0 ltac:(lia)) as D0.
  pose proof (PreH2 2 ltac:(lia)) as D2.
  pose proof (PreH2 3 ltac:(lia)) as D3.
  pose proof (PreH2 4 ltac:(lia)) as D4.
  pose proof (PreH2 6 ltac:(lia)) as D6.
  pose proof (PreH2 7 ltac:(lia)) as D7.
  pose proof (PreH2 8 ltac:(lia)) as D8.
  pose proof (PreH2 9 ltac:(lia)) as D9.
  pose proof (PreH2 10 ltac:(lia)) as D10.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_23 : isbn_correct_safety_wit_23.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_isbn_correct_safety_wit_23_split_goal_1.
  - Goal_apply proof_of_isbn_correct_safety_wit_23_split_goal_2.
Qed.

Lemma proof_of_isbn_correct_safety_wit_24_split_goal_1 : isbn_correct_safety_wit_24_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH2 0 ltac:(lia)) as D0.
  pose proof (PreH2 2 ltac:(lia)) as D2.
  pose proof (PreH2 3 ltac:(lia)) as D3.
  pose proof (PreH2 4 ltac:(lia)) as D4.
  pose proof (PreH2 6 ltac:(lia)) as D6.
  pose proof (PreH2 7 ltac:(lia)) as D7.
  pose proof (PreH2 8 ltac:(lia)) as D8.
  pose proof (PreH2 9 ltac:(lia)) as D9.
  pose proof (PreH2 10 ltac:(lia)) as D10.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_24_split_goal_2 : isbn_correct_safety_wit_24_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH2 0 ltac:(lia)) as D0.
  pose proof (PreH2 2 ltac:(lia)) as D2.
  pose proof (PreH2 3 ltac:(lia)) as D3.
  pose proof (PreH2 4 ltac:(lia)) as D4.
  pose proof (PreH2 6 ltac:(lia)) as D6.
  pose proof (PreH2 7 ltac:(lia)) as D7.
  pose proof (PreH2 8 ltac:(lia)) as D8.
  pose proof (PreH2 9 ltac:(lia)) as D9.
  pose proof (PreH2 10 ltac:(lia)) as D10.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_24 : isbn_correct_safety_wit_24.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_isbn_correct_safety_wit_24_split_goal_1.
  - Goal_apply proof_of_isbn_correct_safety_wit_24_split_goal_2.
Qed.

Lemma proof_of_isbn_correct_safety_wit_25_split_goal_1 : isbn_correct_safety_wit_25_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH2 0 ltac:(lia)) as D0.
  pose proof (PreH2 2 ltac:(lia)) as D2.
  pose proof (PreH2 3 ltac:(lia)) as D3.
  pose proof (PreH2 4 ltac:(lia)) as D4.
  pose proof (PreH2 6 ltac:(lia)) as D6.
  pose proof (PreH2 7 ltac:(lia)) as D7.
  pose proof (PreH2 8 ltac:(lia)) as D8.
  pose proof (PreH2 9 ltac:(lia)) as D9.
  pose proof (PreH2 10 ltac:(lia)) as D10.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_25_split_goal_2 : isbn_correct_safety_wit_25_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH2 0 ltac:(lia)) as D0.
  pose proof (PreH2 2 ltac:(lia)) as D2.
  pose proof (PreH2 3 ltac:(lia)) as D3.
  pose proof (PreH2 4 ltac:(lia)) as D4.
  pose proof (PreH2 6 ltac:(lia)) as D6.
  pose proof (PreH2 7 ltac:(lia)) as D7.
  pose proof (PreH2 8 ltac:(lia)) as D8.
  pose proof (PreH2 9 ltac:(lia)) as D9.
  pose proof (PreH2 10 ltac:(lia)) as D10.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_25 : isbn_correct_safety_wit_25.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_isbn_correct_safety_wit_25_split_goal_1.
  - Goal_apply proof_of_isbn_correct_safety_wit_25_split_goal_2.
Qed.

Lemma proof_of_isbn_correct_safety_wit_52_split_goal_1 : isbn_correct_safety_wit_52_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH2 0 ltac:(lia)) as H0.
  pose proof (PreH2 2 ltac:(lia)) as H2.
  pose proof (PreH2 3 ltac:(lia)) as H3.
  pose proof (PreH2 4 ltac:(lia)) as H4.
  pose proof (PreH2 6 ltac:(lia)) as H6.
  pose proof (PreH2 7 ltac:(lia)) as H7.
  pose proof (PreH2 8 ltac:(lia)) as H8.
  pose proof (PreH2 9 ltac:(lia)) as H9.
  pose proof (PreH2 10 ltac:(lia)) as H10.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_52_split_goal_2 : isbn_correct_safety_wit_52_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH2 0 ltac:(lia)) as H0.
  pose proof (PreH2 2 ltac:(lia)) as H2.
  pose proof (PreH2 3 ltac:(lia)) as H3.
  pose proof (PreH2 4 ltac:(lia)) as H4.
  pose proof (PreH2 6 ltac:(lia)) as H6.
  pose proof (PreH2 7 ltac:(lia)) as H7.
  pose proof (PreH2 8 ltac:(lia)) as H8.
  pose proof (PreH2 9 ltac:(lia)) as H9.
  pose proof (PreH2 10 ltac:(lia)) as H10.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_52 : isbn_correct_safety_wit_52.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_isbn_correct_safety_wit_52_split_goal_1.
  - Goal_apply proof_of_isbn_correct_safety_wit_52_split_goal_2.
Qed.

Lemma proof_of_isbn_correct_safety_wit_53_split_goal_1 : isbn_correct_safety_wit_53_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH2 10 ltac:(lia)) as H10.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_53_split_goal_2 : isbn_correct_safety_wit_53_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH2 10 ltac:(lia)) as H10.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_53 : isbn_correct_safety_wit_53.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_isbn_correct_safety_wit_53_split_goal_1.
  - Goal_apply proof_of_isbn_correct_safety_wit_53_split_goal_2.
Qed.

Lemma proof_of_isbn_correct_safety_wit_54_split_goal_1 : isbn_correct_safety_wit_54_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH2 10 ltac:(lia)) as H10.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_54_split_goal_2 : isbn_correct_safety_wit_54_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH2 10 ltac:(lia)) as H10.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_54 : isbn_correct_safety_wit_54.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_isbn_correct_safety_wit_54_split_goal_1.
  - Goal_apply proof_of_isbn_correct_safety_wit_54_split_goal_2.
Qed.

Lemma proof_of_isbn_correct_safety_wit_55_split_goal_1 : isbn_correct_safety_wit_55_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH2 0 ltac:(lia)) as H0.
  pose proof (PreH2 2 ltac:(lia)) as H2.
  pose proof (PreH2 3 ltac:(lia)) as H3.
  pose proof (PreH2 4 ltac:(lia)) as H4.
  pose proof (PreH2 6 ltac:(lia)) as H6.
  pose proof (PreH2 7 ltac:(lia)) as H7.
  pose proof (PreH2 8 ltac:(lia)) as H8.
  pose proof (PreH2 9 ltac:(lia)) as H9.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_55_split_goal_2 : isbn_correct_safety_wit_55_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH2 0 ltac:(lia)) as H0.
  pose proof (PreH2 2 ltac:(lia)) as H2.
  pose proof (PreH2 3 ltac:(lia)) as H3.
  pose proof (PreH2 4 ltac:(lia)) as H4.
  pose proof (PreH2 6 ltac:(lia)) as H6.
  pose proof (PreH2 7 ltac:(lia)) as H7.
  pose proof (PreH2 8 ltac:(lia)) as H8.
  pose proof (PreH2 9 ltac:(lia)) as H9.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_55 : isbn_correct_safety_wit_55.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_isbn_correct_safety_wit_55_split_goal_1.
  - Goal_apply proof_of_isbn_correct_safety_wit_55_split_goal_2.
Qed.

Lemma proof_of_isbn_correct_safety_wit_56_split_goal_1 : isbn_correct_safety_wit_56_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH2 9 ltac:(lia)) as H9.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_56_split_goal_2 : isbn_correct_safety_wit_56_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH2 9 ltac:(lia)) as H9.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_56 : isbn_correct_safety_wit_56.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_isbn_correct_safety_wit_56_split_goal_1.
  - Goal_apply proof_of_isbn_correct_safety_wit_56_split_goal_2.
Qed.

Lemma proof_of_isbn_correct_safety_wit_57_split_goal_1 : isbn_correct_safety_wit_57_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hd9 : 48 <= Znth 9 l 0 <= 57) by (apply PreH2; lia).
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_57_split_goal_2 : isbn_correct_safety_wit_57_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hd9 : 48 <= Znth 9 l 0 <= 57) by (apply PreH2; lia).
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_57 : isbn_correct_safety_wit_57.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_isbn_correct_safety_wit_57_split_goal_1.
  - Goal_apply proof_of_isbn_correct_safety_wit_57_split_goal_2.
Qed.

Lemma proof_of_isbn_correct_safety_wit_58_split_goal_1 : isbn_correct_safety_wit_58_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hd0 : 48 <= Znth 0 l 0 <= 57) by (apply PreH2; lia).
  assert (Hd2 : 48 <= Znth 2 l 0 <= 57) by (apply PreH2; lia).
  assert (Hd3 : 48 <= Znth 3 l 0 <= 57) by (apply PreH2; lia).
  assert (Hd4 : 48 <= Znth 4 l 0 <= 57) by (apply PreH2; lia).
  assert (Hd6 : 48 <= Znth 6 l 0 <= 57) by (apply PreH2; lia).
  assert (Hd7 : 48 <= Znth 7 l 0 <= 57) by (apply PreH2; lia).
  assert (Hd8 : 48 <= Znth 8 l 0 <= 57) by (apply PreH2; lia).
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_58_split_goal_2 : isbn_correct_safety_wit_58_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hd0 : 48 <= Znth 0 l 0 <= 57) by (apply PreH2; lia).
  assert (Hd2 : 48 <= Znth 2 l 0 <= 57) by (apply PreH2; lia).
  assert (Hd3 : 48 <= Znth 3 l 0 <= 57) by (apply PreH2; lia).
  assert (Hd4 : 48 <= Znth 4 l 0 <= 57) by (apply PreH2; lia).
  assert (Hd6 : 48 <= Znth 6 l 0 <= 57) by (apply PreH2; lia).
  assert (Hd7 : 48 <= Znth 7 l 0 <= 57) by (apply PreH2; lia).
  assert (Hd8 : 48 <= Znth 8 l 0 <= 57) by (apply PreH2; lia).
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_58 : isbn_correct_safety_wit_58.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_isbn_correct_safety_wit_58_split_goal_1.
  - Goal_apply proof_of_isbn_correct_safety_wit_58_split_goal_2.
Qed.

Lemma proof_of_isbn_correct_safety_wit_59_split_goal_1 : isbn_correct_safety_wit_59_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hd8 : 48 <= Znth 8 l 0 <= 57) by (apply PreH2; lia).
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_59_split_goal_2 : isbn_correct_safety_wit_59_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hd8 : 48 <= Znth 8 l 0 <= 57) by (apply PreH2; lia).
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_59 : isbn_correct_safety_wit_59.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_isbn_correct_safety_wit_59_split_goal_1.
  - Goal_apply proof_of_isbn_correct_safety_wit_59_split_goal_2.
Qed.

Lemma proof_of_isbn_correct_safety_wit_60_split_goal_1 : isbn_correct_safety_wit_60_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hd8 : 48 <= Znth 8 l 0 <= 57) by (apply PreH2; lia).
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_60_split_goal_2 : isbn_correct_safety_wit_60_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hd8 : 48 <= Znth 8 l 0 <= 57) by (apply PreH2; lia).
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_60 : isbn_correct_safety_wit_60.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_isbn_correct_safety_wit_60_split_goal_1.
  - Goal_apply proof_of_isbn_correct_safety_wit_60_split_goal_2.
Qed.

Lemma proof_of_isbn_correct_safety_wit_61_split_goal_1 : isbn_correct_safety_wit_61_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hd0 : 48 <= Znth 0 l 0 <= 57) by (apply PreH2; lia).
  assert (Hd2 : 48 <= Znth 2 l 0 <= 57) by (apply PreH2; lia).
  assert (Hd3 : 48 <= Znth 3 l 0 <= 57) by (apply PreH2; lia).
  assert (Hd4 : 48 <= Znth 4 l 0 <= 57) by (apply PreH2; lia).
  assert (Hd6 : 48 <= Znth 6 l 0 <= 57) by (apply PreH2; lia).
  assert (Hd7 : 48 <= Znth 7 l 0 <= 57) by (apply PreH2; lia).
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_61_split_goal_2 : isbn_correct_safety_wit_61_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hd0 : 48 <= Znth 0 l 0 <= 57) by (apply PreH2; lia).
  assert (Hd2 : 48 <= Znth 2 l 0 <= 57) by (apply PreH2; lia).
  assert (Hd3 : 48 <= Znth 3 l 0 <= 57) by (apply PreH2; lia).
  assert (Hd4 : 48 <= Znth 4 l 0 <= 57) by (apply PreH2; lia).
  assert (Hd6 : 48 <= Znth 6 l 0 <= 57) by (apply PreH2; lia).
  assert (Hd7 : 48 <= Znth 7 l 0 <= 57) by (apply PreH2; lia).
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_61 : isbn_correct_safety_wit_61.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_isbn_correct_safety_wit_61_split_goal_1.
  - Goal_apply proof_of_isbn_correct_safety_wit_61_split_goal_2.
Qed.

Lemma proof_of_isbn_correct_safety_wit_62_split_goal_1 : isbn_correct_safety_wit_62_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hidx7 : ((0 <= 7 /\ 7 < 11) /\ 7 <> 1) /\ 7 <> 5) by lia.
  pose proof (PreH2 7 Hidx7) as Hdigit7.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_62_split_goal_2 : isbn_correct_safety_wit_62_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hidx7 : ((0 <= 7 /\ 7 < 11) /\ 7 <> 1) /\ 7 <> 5) by lia.
  pose proof (PreH2 7 Hidx7) as Hdigit7.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_62 : isbn_correct_safety_wit_62.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_isbn_correct_safety_wit_62_split_goal_1.
  - Goal_apply proof_of_isbn_correct_safety_wit_62_split_goal_2.
Qed.

Lemma proof_of_isbn_correct_safety_wit_63_split_goal_1 : isbn_correct_safety_wit_63_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hidx7 : ((0 <= 7 /\ 7 < 11) /\ 7 <> 1) /\ 7 <> 5) by lia.
  pose proof (PreH2 7 Hidx7) as Hdigit7.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_63_split_goal_2 : isbn_correct_safety_wit_63_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hidx7 : ((0 <= 7 /\ 7 < 11) /\ 7 <> 1) /\ 7 <> 5) by lia.
  pose proof (PreH2 7 Hidx7) as Hdigit7.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_63 : isbn_correct_safety_wit_63.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_isbn_correct_safety_wit_63_split_goal_1.
  - Goal_apply proof_of_isbn_correct_safety_wit_63_split_goal_2.
Qed.

Lemma proof_of_isbn_correct_safety_wit_64_split_goal_1 : isbn_correct_safety_wit_64_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hidx0 : ((0 <= 0 /\ 0 < 11) /\ 0 <> 1) /\ 0 <> 5) by lia.
  pose proof (PreH2 0 Hidx0) as Hdigit0.
  assert (Hidx2 : ((0 <= 2 /\ 2 < 11) /\ 2 <> 1) /\ 2 <> 5) by lia.
  pose proof (PreH2 2 Hidx2) as Hdigit2.
  assert (Hidx3 : ((0 <= 3 /\ 3 < 11) /\ 3 <> 1) /\ 3 <> 5) by lia.
  pose proof (PreH2 3 Hidx3) as Hdigit3.
  assert (Hidx4 : ((0 <= 4 /\ 4 < 11) /\ 4 <> 1) /\ 4 <> 5) by lia.
  pose proof (PreH2 4 Hidx4) as Hdigit4.
  assert (Hidx6 : ((0 <= 6 /\ 6 < 11) /\ 6 <> 1) /\ 6 <> 5) by lia.
  pose proof (PreH2 6 Hidx6) as Hdigit6.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_64_split_goal_2 : isbn_correct_safety_wit_64_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hidx0 : ((0 <= 0 /\ 0 < 11) /\ 0 <> 1) /\ 0 <> 5) by lia.
  pose proof (PreH2 0 Hidx0) as Hdigit0.
  assert (Hidx2 : ((0 <= 2 /\ 2 < 11) /\ 2 <> 1) /\ 2 <> 5) by lia.
  pose proof (PreH2 2 Hidx2) as Hdigit2.
  assert (Hidx3 : ((0 <= 3 /\ 3 < 11) /\ 3 <> 1) /\ 3 <> 5) by lia.
  pose proof (PreH2 3 Hidx3) as Hdigit3.
  assert (Hidx4 : ((0 <= 4 /\ 4 < 11) /\ 4 <> 1) /\ 4 <> 5) by lia.
  pose proof (PreH2 4 Hidx4) as Hdigit4.
  assert (Hidx6 : ((0 <= 6 /\ 6 < 11) /\ 6 <> 1) /\ 6 <> 5) by lia.
  pose proof (PreH2 6 Hidx6) as Hdigit6.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_64 : isbn_correct_safety_wit_64.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_isbn_correct_safety_wit_64_split_goal_1.
  - Goal_apply proof_of_isbn_correct_safety_wit_64_split_goal_2.
Qed.

Lemma proof_of_isbn_correct_safety_wit_65_split_goal_1 : isbn_correct_safety_wit_65_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hidx6 : ((0 <= 6 /\ 6 < 11) /\ 6 <> 1) /\ 6 <> 5) by lia.
  pose proof (PreH2 6 Hidx6) as Hdigit6.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_65_split_goal_2 : isbn_correct_safety_wit_65_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hidx6 : ((0 <= 6 /\ 6 < 11) /\ 6 <> 1) /\ 6 <> 5) by lia.
  pose proof (PreH2 6 Hidx6) as Hdigit6.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_65 : isbn_correct_safety_wit_65.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_isbn_correct_safety_wit_65_split_goal_1.
  - Goal_apply proof_of_isbn_correct_safety_wit_65_split_goal_2.
Qed.

Lemma proof_of_isbn_correct_safety_wit_66_split_goal_1 : isbn_correct_safety_wit_66_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hidx6 : ((0 <= 6 /\ 6 < 11) /\ 6 <> 1) /\ 6 <> 5) by lia.
  pose proof (PreH2 6 Hidx6) as Hdigit6.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_66_split_goal_2 : isbn_correct_safety_wit_66_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hidx6 : ((0 <= 6 /\ 6 < 11) /\ 6 <> 1) /\ 6 <> 5) by lia.
  pose proof (PreH2 6 Hidx6) as Hdigit6.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_66 : isbn_correct_safety_wit_66.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_isbn_correct_safety_wit_66_split_goal_1.
  - Goal_apply proof_of_isbn_correct_safety_wit_66_split_goal_2.
Qed.

Lemma proof_of_isbn_correct_safety_wit_67_split_goal_1 : isbn_correct_safety_wit_67_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  match goal with
  | Hdigits : forall i : Z, _ -> _ |- _ =>
      pose proof (Hdigits 0 ltac:(lia)) as Hdigit0;
      pose proof (Hdigits 2 ltac:(lia)) as Hdigit2;
      pose proof (Hdigits 3 ltac:(lia)) as Hdigit3;
      pose proof (Hdigits 4 ltac:(lia)) as Hdigit4
  end.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_67_split_goal_2 : isbn_correct_safety_wit_67_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  match goal with
  | Hdigits : forall i : Z, _ -> _ |- _ =>
      pose proof (Hdigits 0 ltac:(lia)) as Hdigit0;
      pose proof (Hdigits 2 ltac:(lia)) as Hdigit2;
      pose proof (Hdigits 3 ltac:(lia)) as Hdigit3;
      pose proof (Hdigits 4 ltac:(lia)) as Hdigit4
  end.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_67 : isbn_correct_safety_wit_67.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_isbn_correct_safety_wit_67_split_goal_1.
  - Goal_apply proof_of_isbn_correct_safety_wit_67_split_goal_2.
Qed.

Lemma proof_of_isbn_correct_safety_wit_68_split_goal_1 : isbn_correct_safety_wit_68_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  match goal with
  | Hdigits : forall i : Z, _ -> _ |- _ =>
      pose proof (Hdigits 4 ltac:(lia)) as Hdigit4
  end.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_68_split_goal_2 : isbn_correct_safety_wit_68_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  match goal with
  | Hdigits : forall i : Z, _ -> _ |- _ =>
      pose proof (Hdigits 4 ltac:(lia)) as Hdigit4
  end.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_68 : isbn_correct_safety_wit_68.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_isbn_correct_safety_wit_68_split_goal_1.
  - Goal_apply proof_of_isbn_correct_safety_wit_68_split_goal_2.
Qed.

Lemma proof_of_isbn_correct_safety_wit_69_split_goal_1 : isbn_correct_safety_wit_69_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  match goal with
  | Hdigits : forall i : Z, _ -> _ |- _ =>
      pose proof (Hdigits 4 ltac:(lia)) as Hdigit4
  end.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_69_split_goal_2 : isbn_correct_safety_wit_69_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  match goal with
  | Hdigits : forall i : Z, _ -> _ |- _ =>
      pose proof (Hdigits 4 ltac:(lia)) as Hdigit4
  end.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_69 : isbn_correct_safety_wit_69.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_isbn_correct_safety_wit_69_split_goal_1.
  - Goal_apply proof_of_isbn_correct_safety_wit_69_split_goal_2.
Qed.

Lemma proof_of_isbn_correct_safety_wit_70_split_goal_1 : isbn_correct_safety_wit_70_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  match goal with
  | Hdigits : forall i : Z, _ -> _ |- _ =>
      pose proof (Hdigits 0 ltac:(lia)) as Hdigit0;
      pose proof (Hdigits 2 ltac:(lia)) as Hdigit2;
      pose proof (Hdigits 3 ltac:(lia)) as Hdigit3
  end.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_70_split_goal_2 : isbn_correct_safety_wit_70_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  match goal with
  | Hdigits : forall i : Z, _ -> _ |- _ =>
      pose proof (Hdigits 0 ltac:(lia)) as Hdigit0;
      pose proof (Hdigits 2 ltac:(lia)) as Hdigit2;
      pose proof (Hdigits 3 ltac:(lia)) as Hdigit3
  end.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_70 : isbn_correct_safety_wit_70.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_isbn_correct_safety_wit_70_split_goal_1.
  - Goal_apply proof_of_isbn_correct_safety_wit_70_split_goal_2.
Qed.

Lemma proof_of_isbn_correct_safety_wit_71_split_goal_1 : isbn_correct_safety_wit_71_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  match goal with
  | Hdigits : forall i : Z, _ -> _ |- _ =>
      pose proof (Hdigits 3 ltac:(lia)) as Hdigit3
  end.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_71_split_goal_2 : isbn_correct_safety_wit_71_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  match goal with
  | Hdigits : forall i : Z, _ -> _ |- _ =>
      pose proof (Hdigits 3 ltac:(lia)) as Hdigit3
  end.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_71 : isbn_correct_safety_wit_71.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_isbn_correct_safety_wit_71_split_goal_1.
  - Goal_apply proof_of_isbn_correct_safety_wit_71_split_goal_2.
Qed.

Lemma proof_of_isbn_correct_safety_wit_72_split_goal_1 : isbn_correct_safety_wit_72_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH2 0 ltac:(lia)) as D0.
  pose proof (PreH2 2 ltac:(lia)) as D2.
  pose proof (PreH2 3 ltac:(lia)) as D3.
  pose proof (PreH2 4 ltac:(lia)) as D4.
  pose proof (PreH2 6 ltac:(lia)) as D6.
  pose proof (PreH2 7 ltac:(lia)) as D7.
  pose proof (PreH2 8 ltac:(lia)) as D8.
  pose proof (PreH2 9 ltac:(lia)) as D9.
  pose proof (PreH2 10 ltac:(lia)) as D10.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_72_split_goal_2 : isbn_correct_safety_wit_72_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH2 0 ltac:(lia)) as D0.
  pose proof (PreH2 2 ltac:(lia)) as D2.
  pose proof (PreH2 3 ltac:(lia)) as D3.
  pose proof (PreH2 4 ltac:(lia)) as D4.
  pose proof (PreH2 6 ltac:(lia)) as D6.
  pose proof (PreH2 7 ltac:(lia)) as D7.
  pose proof (PreH2 8 ltac:(lia)) as D8.
  pose proof (PreH2 9 ltac:(lia)) as D9.
  pose proof (PreH2 10 ltac:(lia)) as D10.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_72 : isbn_correct_safety_wit_72.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_isbn_correct_safety_wit_72_split_goal_1.
  - Goal_apply proof_of_isbn_correct_safety_wit_72_split_goal_2.
Qed.

Lemma proof_of_isbn_correct_safety_wit_73_split_goal_1 : isbn_correct_safety_wit_73_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH2 0 ltac:(lia)) as D0.
  pose proof (PreH2 2 ltac:(lia)) as D2.
  pose proof (PreH2 3 ltac:(lia)) as D3.
  pose proof (PreH2 4 ltac:(lia)) as D4.
  pose proof (PreH2 6 ltac:(lia)) as D6.
  pose proof (PreH2 7 ltac:(lia)) as D7.
  pose proof (PreH2 8 ltac:(lia)) as D8.
  pose proof (PreH2 9 ltac:(lia)) as D9.
  pose proof (PreH2 10 ltac:(lia)) as D10.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_73_split_goal_2 : isbn_correct_safety_wit_73_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH2 0 ltac:(lia)) as D0.
  pose proof (PreH2 2 ltac:(lia)) as D2.
  pose proof (PreH2 3 ltac:(lia)) as D3.
  pose proof (PreH2 4 ltac:(lia)) as D4.
  pose proof (PreH2 6 ltac:(lia)) as D6.
  pose proof (PreH2 7 ltac:(lia)) as D7.
  pose proof (PreH2 8 ltac:(lia)) as D8.
  pose proof (PreH2 9 ltac:(lia)) as D9.
  pose proof (PreH2 10 ltac:(lia)) as D10.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_73 : isbn_correct_safety_wit_73.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_isbn_correct_safety_wit_73_split_goal_1.
  - Goal_apply proof_of_isbn_correct_safety_wit_73_split_goal_2.
Qed.

Lemma proof_of_isbn_correct_safety_wit_74_split_goal_1 : isbn_correct_safety_wit_74_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH2 0 ltac:(lia)) as D0.
  pose proof (PreH2 2 ltac:(lia)) as D2.
  pose proof (PreH2 3 ltac:(lia)) as D3.
  pose proof (PreH2 4 ltac:(lia)) as D4.
  pose proof (PreH2 6 ltac:(lia)) as D6.
  pose proof (PreH2 7 ltac:(lia)) as D7.
  pose proof (PreH2 8 ltac:(lia)) as D8.
  pose proof (PreH2 9 ltac:(lia)) as D9.
  pose proof (PreH2 10 ltac:(lia)) as D10.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_74_split_goal_2 : isbn_correct_safety_wit_74_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH2 0 ltac:(lia)) as D0.
  pose proof (PreH2 2 ltac:(lia)) as D2.
  pose proof (PreH2 3 ltac:(lia)) as D3.
  pose proof (PreH2 4 ltac:(lia)) as D4.
  pose proof (PreH2 6 ltac:(lia)) as D6.
  pose proof (PreH2 7 ltac:(lia)) as D7.
  pose proof (PreH2 8 ltac:(lia)) as D8.
  pose proof (PreH2 9 ltac:(lia)) as D9.
  pose proof (PreH2 10 ltac:(lia)) as D10.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_74 : isbn_correct_safety_wit_74.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_isbn_correct_safety_wit_74_split_goal_1.
  - Goal_apply proof_of_isbn_correct_safety_wit_74_split_goal_2.
Qed.

Lemma proof_of_isbn_correct_safety_wit_75_split_goal_1 : isbn_correct_safety_wit_75_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH2 0 ltac:(lia)) as D0.
  pose proof (PreH2 2 ltac:(lia)) as D2.
  pose proof (PreH2 3 ltac:(lia)) as D3.
  pose proof (PreH2 4 ltac:(lia)) as D4.
  pose proof (PreH2 6 ltac:(lia)) as D6.
  pose proof (PreH2 7 ltac:(lia)) as D7.
  pose proof (PreH2 8 ltac:(lia)) as D8.
  pose proof (PreH2 9 ltac:(lia)) as D9.
  pose proof (PreH2 10 ltac:(lia)) as D10.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_75_split_goal_2 : isbn_correct_safety_wit_75_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH2 0 ltac:(lia)) as D0.
  pose proof (PreH2 2 ltac:(lia)) as D2.
  pose proof (PreH2 3 ltac:(lia)) as D3.
  pose proof (PreH2 4 ltac:(lia)) as D4.
  pose proof (PreH2 6 ltac:(lia)) as D6.
  pose proof (PreH2 7 ltac:(lia)) as D7.
  pose proof (PreH2 8 ltac:(lia)) as D8.
  pose proof (PreH2 9 ltac:(lia)) as D9.
  pose proof (PreH2 10 ltac:(lia)) as D10.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_75 : isbn_correct_safety_wit_75.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_isbn_correct_safety_wit_75_split_goal_1.
  - Goal_apply proof_of_isbn_correct_safety_wit_75_split_goal_2.
Qed.

Lemma proof_of_isbn_correct_safety_wit_76_split_goal_1 : isbn_correct_safety_wit_76_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH2 0 ltac:(lia)) as D0.
  pose proof (PreH2 2 ltac:(lia)) as D2.
  pose proof (PreH2 3 ltac:(lia)) as D3.
  pose proof (PreH2 4 ltac:(lia)) as D4.
  pose proof (PreH2 6 ltac:(lia)) as D6.
  pose proof (PreH2 7 ltac:(lia)) as D7.
  pose proof (PreH2 8 ltac:(lia)) as D8.
  pose proof (PreH2 9 ltac:(lia)) as D9.
  pose proof (PreH2 10 ltac:(lia)) as D10.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_76_split_goal_2 : isbn_correct_safety_wit_76_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH2 0 ltac:(lia)) as D0.
  pose proof (PreH2 2 ltac:(lia)) as D2.
  pose proof (PreH2 3 ltac:(lia)) as D3.
  pose proof (PreH2 4 ltac:(lia)) as D4.
  pose proof (PreH2 6 ltac:(lia)) as D6.
  pose proof (PreH2 7 ltac:(lia)) as D7.
  pose proof (PreH2 8 ltac:(lia)) as D8.
  pose proof (PreH2 9 ltac:(lia)) as D9.
  pose proof (PreH2 10 ltac:(lia)) as D10.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_76 : isbn_correct_safety_wit_76.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_isbn_correct_safety_wit_76_split_goal_1.
  - Goal_apply proof_of_isbn_correct_safety_wit_76_split_goal_2.
Qed.

Lemma proof_of_isbn_correct_safety_wit_111_split_goal_1 : isbn_correct_safety_wit_111_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  match goal with
  | |- context [ Z.rem ?a 11 ] => pose proof (Z.rem_bound_abs a 11 ltac:(lia)) as Hrem
  end.
  change (Z.abs 11) with 11 in Hrem.
  rewrite Z.abs_lt in Hrem. lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_111_split_goal_2 : isbn_correct_safety_wit_111_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  match goal with
  | |- context [ Z.rem ?a 11 ] => pose proof (Z.rem_bound_abs a 11 ltac:(lia)) as Hrem
  end.
  change (Z.abs 11) with 11 in Hrem.
  rewrite Z.abs_lt in Hrem. lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_111 : isbn_correct_safety_wit_111.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_isbn_correct_safety_wit_111_split_goal_1.
  - Goal_apply proof_of_isbn_correct_safety_wit_111_split_goal_2.
Qed.

Lemma proof_of_isbn_correct_safety_wit_113_split_goal_1 : isbn_correct_safety_wit_113_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  match goal with
  | |- context [ Z.rem ?a 11 ] => pose proof (Z.rem_bound_abs a 11 ltac:(lia)) as Hrem
  end.
  change (Z.abs 11) with 11 in Hrem.
  rewrite Z.abs_lt in Hrem. lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_113_split_goal_2 : isbn_correct_safety_wit_113_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  match goal with
  | |- context [ Z.rem ?a 11 ] => pose proof (Z.rem_bound_abs a 11 ltac:(lia)) as Hrem
  end.
  change (Z.abs 11) with 11 in Hrem.
  rewrite Z.abs_lt in Hrem. lia.
Qed.

Lemma proof_of_isbn_correct_safety_wit_113 : isbn_correct_safety_wit_113.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_isbn_correct_safety_wit_113_split_goal_1.
  - Goal_apply proof_of_isbn_correct_safety_wit_113_split_goal_2.
Qed.

Lemma proof_of_isbn_correct_return_wit_1_split_goal_1 : isbn_correct_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH4 0 ltac:(lia)) as H0.
  pose proof (PreH4 2 ltac:(lia)) as H2.
  pose proof (PreH4 3 ltac:(lia)) as H3.
  pose proof (PreH4 4 ltac:(lia)) as H4.
  pose proof (PreH4 6 ltac:(lia)) as H6.
  pose proof (PreH4 7 ltac:(lia)) as H7.
  pose proof (PreH4 8 ltac:(lia)) as H8.
  pose proof (PreH4 9 ltac:(lia)) as H9.
  pose proof (PreH4 10 ltac:(lia)) as H10.
  rewrite Z.rem_mod_nonneg in * by lia.
  unfold ISBNResult, ISBNChecksum.
  match goal with H : ?r = (10%Z) |- _ => rewrite H end.
  right. split; [assumption |].
  split; [reflexivity |].
  rewrite Znth_replace_Znth_Diff by lia.
  assumption.
Qed.

Lemma proof_of_isbn_correct_return_wit_1 : isbn_correct_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_isbn_correct_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_isbn_correct_return_wit_2_split_goal_1 : isbn_correct_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH4 0 ltac:(lia)) as H0.
  pose proof (PreH4 2 ltac:(lia)) as H2.
  pose proof (PreH4 3 ltac:(lia)) as H3.
  pose proof (PreH4 4 ltac:(lia)) as H4.
  pose proof (PreH4 6 ltac:(lia)) as H6.
  pose proof (PreH4 7 ltac:(lia)) as H7.
  pose proof (PreH4 8 ltac:(lia)) as H8.
  pose proof (PreH4 9 ltac:(lia)) as H9.
  pose proof (PreH4 10 ltac:(lia)) as H10.
  rewrite Z.rem_mod_nonneg in * by lia.
  unfold ISBNResult, ISBNChecksum.
  match goal with H : ?r <> (10%Z) |- _ =>
    let Hb := fresh "Hb" in
    let Heq := fresh "Heq" in
    assert (Hb : 0 <= r < 11) by (apply Z.mod_pos_bound; lia);
    assert (Heq : Z.eqb r 10 = false) by (apply Z.eqb_neq; exact H);
    rewrite Heq;
    rewrite signed_last_nbits_eq by (try lia; change (-128 <= 48 + r < 128); lia)
  end.
  right. split; [assumption |].
  split; [reflexivity |].
  rewrite Znth_replace_Znth_Diff by lia.
  assumption.
Qed.

Lemma proof_of_isbn_correct_return_wit_2 : isbn_correct_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_isbn_correct_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_isbn_correct_return_wit_3_split_goal_1 : isbn_correct_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH4 0 ltac:(lia)) as H0.
  pose proof (PreH4 2 ltac:(lia)) as H2.
  pose proof (PreH4 3 ltac:(lia)) as H3.
  pose proof (PreH4 4 ltac:(lia)) as H4.
  pose proof (PreH4 6 ltac:(lia)) as H6.
  pose proof (PreH4 7 ltac:(lia)) as H7.
  pose proof (PreH4 8 ltac:(lia)) as H8.
  pose proof (PreH4 9 ltac:(lia)) as H9.
  pose proof (PreH4 10 ltac:(lia)) as H10.
  rewrite Z.rem_mod_nonneg in * by lia.
  unfold ISBNResult, ISBNChecksum.
  match goal with H : ?r <> (10%Z) |- _ =>
    let Hb := fresh "Hb" in
    let Heq := fresh "Heq" in
    assert (Hb : 0 <= r < 11) by (apply Z.mod_pos_bound; lia);
    assert (Heq : Z.eqb r 10 = false) by (apply Z.eqb_neq; exact H);
    rewrite Heq;
    rewrite signed_last_nbits_eq by (try lia; change (-128 <= 48 + r < 128); lia)
  end.
  right. split; [assumption |].
  split; [reflexivity |].
  rewrite Znth_replace_Znth_Diff by lia.
  assumption.
Qed.

Lemma proof_of_isbn_correct_return_wit_3 : isbn_correct_return_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_isbn_correct_return_wit_3_split_goal_1.
Qed.

Lemma proof_of_isbn_correct_return_wit_4_split_goal_1 : isbn_correct_return_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (isbn_weighted_nonnegative__right_result l PreH4) as Hnonneg.
  try rewrite (Z.rem_mod_nonneg _ 11 Hnonneg ltac:(lia)) in PreH2.
  unfold ISBNResult, ISBNChecksum.
  rewrite PreH2.
  cbn [Z.eqb].
  left. split; [exact PreH9|].
  rewrite (right_prefix_contents__right_result l PreH3).
  split; reflexivity.
Qed.

Lemma proof_of_isbn_correct_return_wit_4 : isbn_correct_return_wit_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_isbn_correct_return_wit_4_split_goal_1.
Qed.

Lemma proof_of_isbn_correct_return_wit_5_split_goal_1 : isbn_correct_return_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (isbn_weighted_nonnegative__right_result l PreH4) as Hnonneg.
  try rewrite (Z.rem_mod_nonneg _ 11 Hnonneg ltac:(lia)) in PreH1.
  rewrite (Z.rem_mod_nonneg _ 11 Hnonneg ltac:(lia)) in PreH2.
  unfold ISBNResult, ISBNChecksum.
  match goal with
  | |- context [Z.eqb ?r 10] => destruct (Z.eqb_spec r 10) as [Heq|Hneq]
  end; [contradiction|].
  left. split; [exact PreH1|].
  rewrite (right_prefix_contents__right_result l PreH3).
  split; reflexivity.
Qed.

Lemma proof_of_isbn_correct_return_wit_5 : isbn_correct_return_wit_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_isbn_correct_return_wit_5_split_goal_1.
Qed.

Lemma proof_of_isbn_correct_return_wit_6_split_goal_1 : isbn_correct_return_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  exfalso.
  match type of PreH2 with
  | Z.rem ?x 11 <> 10 => pose proof (Z.rem_bound_pos x 11 (isbn_weighted_nonnegative__right_result l PreH4) ltac:(lia)) as Hmod
  end.
  lia.
Qed.

Lemma proof_of_isbn_correct_return_wit_6 : isbn_correct_return_wit_6.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_isbn_correct_return_wit_6_split_goal_1.
Qed.
