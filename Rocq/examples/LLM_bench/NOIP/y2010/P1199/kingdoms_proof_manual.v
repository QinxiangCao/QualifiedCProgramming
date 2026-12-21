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
From SimpleC.EE.LLM_bench.NOIP.y2010.P1199 Require Import kingdoms_c_program kingdoms_goal.
From SimpleC.EE.LLM_bench.NOIP.y2010.P1199 Require Import kingdoms_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2010.P1199.kingdoms_lib.
Local Open Scope sac.

Lemma proof_of_three_kingdoms_entail_wit_1 : three_kingdoms_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  Exists k 0 0.
  split_pure_spatial.
  - cancel.
    cancel (&("row") # Int |-> 0).
    cancel (&("answer") # Int |-> 0).
    cancel (&("strength") # Ptr |-> strength).
    cancel (&("n") # Int |-> n).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    apply rows_best_zero__initialization.
Qed.

Lemma proof_of_three_kingdoms_entail_wit_2 : three_kingdoms_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  Exists k row 0 0 0 answer.
  split_pure_spatial.
  - cancel.
    cancel (&("column") # Int |-> 0).
    cancel (&("second") # Int |-> 0).
    cancel (&("largest") # Int |-> 0).
    cancel (&("strength") # Ptr |-> strength).
    cancel (&("n") # Int |-> n).
    cancel (&("row") # Int |-> row).
    cancel (&("answer") # Int |-> answer).
  - split_pures; dump_pre_spatial; try assumption; try nia.
    apply row_top_two_zero__initialization.
Qed.

Lemma proof_of_three_kingdoms_entail_wit_3_1 : three_kingdoms_entail_wit_3_1.
Proof.
 LLM_pre_process ltac:(lia || nia || int_auto).
 pose proof ((proj1 PreH18) (row*n+column)
   ltac:(split; [exact PreH11|apply PreH12; exact PreH3])) as BV.
 pose proof (kingdoms_row_extend__row_transitions a n row column largest second
   PreH9 PreH2 ltac:(lia) ltac:(lia) PreH20) as Hnew.
 rewrite Z.max_r in Hnew by lia.
 rewrite Z.min_l in Hnew by lia.
 rewrite Z.max_r in Hnew by lia.
 Exists k row (column+1) largest (Znth (row*n+column) a 0) answer.
 split_pure_spatial.
 - cancel (IntArray.full strength (n*n) a). cancel.
 - split_pures; dump_pre_spatial; first [assumption | nia].
Qed.

Lemma proof_of_three_kingdoms_entail_wit_3_2 : three_kingdoms_entail_wit_3_2.
Proof.
 LLM_pre_process ltac:(lia || nia || int_auto).
 pose proof ((proj1 PreH19) (row*n+column)
   ltac:(split; [exact PreH12|apply PreH13; exact PreH4])) as BV.
 pose proof (kingdoms_row_extend__row_transitions a n row column largest second
   PreH10 PreH3 ltac:(lia) ltac:(lia) PreH21) as Hnew.
 rewrite Z.max_l in Hnew by lia.
 rewrite Z.min_r in Hnew by lia.
 rewrite Z.max_r in Hnew by lia.
 Exists k row (column+1) (Znth (row*n+column) a 0) largest answer.
 split_pure_spatial.
 - cancel (IntArray.full strength (n*n) a). cancel.
 - split_pures; dump_pre_spatial; first [assumption | nia].
Qed.

Lemma proof_of_three_kingdoms_entail_wit_3_3 : three_kingdoms_entail_wit_3_3.
Proof.
 LLM_pre_process ltac:(lia || nia || int_auto).
 pose proof ((proj1 PreH19) (row*n+column)
   ltac:(split; [exact PreH12|apply PreH13; exact PreH4])) as BV.
 pose proof (kingdoms_row_extend__row_transitions a n row column largest second
   PreH10 PreH3 ltac:(lia) ltac:(lia) PreH21) as Hnew.
 rewrite Z.max_l in Hnew by lia.
 rewrite Z.min_r in Hnew by lia.
 rewrite Z.max_l in Hnew by lia.
 Exists k row (column+1) second largest answer.
 split_pure_spatial.
 - cancel (IntArray.full strength (n*n) a). cancel.
 - split_pures; dump_pre_spatial; first [assumption | nia].
Qed.

Lemma proof_of_three_kingdoms_entail_wit_3_4 : three_kingdoms_entail_wit_3_4.
Proof.
 LLM_pre_process ltac:(lia || nia || int_auto).
 assert (Hnew: KingdomsRowTopTwo a n row (column+1) largest second).
 { rewrite PreH1 in *. apply kingdoms_row_skip__row_transitions. exact PreH19. }
 Exists k row (column+1) second largest answer.
 split_pure_spatial.
 - cancel (IntArray.full strength (n*n) a). cancel.
 - split_pures; dump_pre_spatial; first [assumption | nia].
Qed.

Lemma proof_of_three_kingdoms_entail_wit_4_1 : three_kingdoms_entail_wit_4_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (column = n) by lia. subst column.
  pose proof (kingdoms_rows_extend__row_aggregation a n row answer
    largest second ltac:(lia) PreH18 PreH19) as Hbest.
  rewrite Z.max_r in Hbest by lia.
  Exists k (row + 1) second.
  split_pure_spatial.
  - cancel (IntArray.full strength (n * n) a).
    cancel ((&("strength")) # Ptr |-> strength).
    cancel ((&("n")) # Int |-> n).
    cancel ((&("row")) # Int |-> (row + 1)).
    cancel.
  - split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_three_kingdoms_entail_wit_4_2 : three_kingdoms_entail_wit_4_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (column = n) by lia. subst column.
  pose proof (kingdoms_rows_extend__row_aggregation a n row answer
    largest second ltac:(lia) PreH18 PreH19) as Hbest.
  rewrite Z.max_l in Hbest by lia.
  Exists k (row + 1) answer.
  split_pure_spatial.
  - cancel (IntArray.full strength (n * n) a).
    cancel ((&("strength")) # Ptr |-> strength).
    cancel ((&("n")) # Int |-> n).
    cancel ((&("row")) # Int |-> (row + 1)).
    cancel.
  - split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_three_kingdoms_return_wit_1_split_goal_1 : three_kingdoms_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  assert (row = n) by lia.
  subst row.
  rewrite <- PreH5.
  destruct PreH10 as [Hbounds [Hdiagonal [Hsymmetry Hunique]]].
  eapply (kingdoms_game_characterization__game_result a n k answer 1000000000).
  - exact PreH3.
  - exact PreH5.
  - intros x y Hx Hy.
    apply Hbounds. nia.
  - exact Hdiagonal.
  - exact Hsymmetry.
  - exact Hunique.
  - exact PreH11.
Qed.

Lemma proof_of_three_kingdoms_return_wit_1 : three_kingdoms_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_three_kingdoms_return_wit_1_split_goal_1.
Qed.
