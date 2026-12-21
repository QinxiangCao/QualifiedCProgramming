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
From SimpleC.EE.LLM_bench.NOIP.y2000.P1017 Require Import P1017_goal.
From SimpleC.EE.LLM_bench.NOIP.y2000.P1017 Require Import P1017_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_lib.
Local Open Scope sac.

Lemma proof_of_P1017_safety_wit_12_split_goal_1 : P1017_safety_wit_12_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (quotient_machine_bound__initialization_safety n_2 base ltac:(lia) ltac:(lia)) as Hquot.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_P1017_safety_wit_12_split_goal_2 : P1017_safety_wit_12_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (quotient_machine_bound__initialization_safety n_2 base ltac:(lia) ltac:(lia)) as Hquot.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_P1017_safety_wit_12 : P1017_safety_wit_12.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P1017_safety_wit_12_split_goal_1.
  - Goal_apply proof_of_P1017_safety_wit_12_split_goal_2.
Qed. 

Lemma proof_of_P1017_safety_wit_14_split_goal_1 : P1017_safety_wit_14_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (quotient_machine_bound__initialization_safety n_2 base ltac:(lia) ltac:(lia)) as Hquot.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_P1017_safety_wit_14_split_goal_2 : P1017_safety_wit_14_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (quotient_machine_bound__initialization_safety n_2 base ltac:(lia) ltac:(lia)) as Hquot.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_P1017_safety_wit_14 : P1017_safety_wit_14.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P1017_safety_wit_14_split_goal_1.
  - Goal_apply proof_of_P1017_safety_wit_14_split_goal_2.
Qed. 

Lemma proof_of_P1017_entail_wit_1 : P1017_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (IntArray.full_shape_to_full digits 32).
  Intros contents.
  Exists contents.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial;
      rewrite ?sublist_nil, ?empty_value__initialization_safety;
      cbn [Z.pow]; try constructor; try lia.
    unfold NegBaseMagnitude.
    destruct (n =? 0)%Z; destruct (0 <? n)%Z; lia.
Qed. 

Lemma proof_of_P1017_entail_wit_2_1_split_goal_1 : P1017_entail_wit_2_1_split_goal_1.
Proof. Abort.

Lemma proof_of_P1017_entail_wit_2_1_split_goal_2 : P1017_entail_wit_2_1_split_goal_2.
Proof. Abort.

Lemma proof_of_P1017_entail_wit_2_1_split_goal_3 : P1017_entail_wit_2_1_split_goal_3.
Proof. Abort.

Lemma proof_of_P1017_entail_wit_2_1_split_goal_4 : P1017_entail_wit_2_1_split_goal_4.
Proof. Abort.

Lemma proof_of_P1017_entail_wit_2_1_split_goal_5 : P1017_entail_wit_2_1_split_goal_5.
Proof. Abort.

Lemma proof_of_P1017_entail_wit_2_1_split_goal_6 : P1017_entail_wit_2_1_split_goal_6.
Proof. Abort.

Lemma proof_of_P1017_entail_wit_2_1_split_goal_7 : P1017_entail_wit_2_1_split_goal_7.
Proof. Abort.

Lemma proof_of_P1017_entail_wit_2_1_split_goal_8 : P1017_entail_wit_2_1_split_goal_8.
Proof. Abort.

Lemma proof_of_P1017_entail_wit_2_1 : P1017_entail_wit_2_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  prop_apply_p (IntArray.full_Zlength digits 32 (replace_Znth len (Z.rem n_2 base - base) contents)).
  Intros_p Hlength.
  rewrite Zlength_replace_Znth in Hlength.
  assert (Hr : base < Z.rem n_2 base < -base).
  { pose proof (Z.rem_bound_abs n_2 base ltac:(lia)) as Hrem.
    rewrite (Z.abs_neq base ltac:(lia)) in Hrem.
    apply Z.abs_lt in Hrem. lia. }
  pose proof (Z.quot_rem' n_2 base) as He.
  pose proof (step__digit_transition base n n_2 len contents (Z.quot n_2 base + 1) (Z.rem n_2 base - base)
    ltac:(lia) ltac:(lia) ltac:(lia) Hlength ltac:(tauto)
    ltac:(nia) ltac:(lia) ltac:(eassumption) ltac:(eassumption)
    ltac:(eassumption) ltac:(eassumption) ltac:(eassumption)) as Hstep.
  Exists (replace_Znth len (Z.rem n_2 base - base) contents).
  split_pure_spatial; [cancel|].
  split_pures; dump_pre_spatial; tauto.
Qed.

Lemma proof_of_P1017_entail_wit_2_2_split_goal_1 : P1017_entail_wit_2_2_split_goal_1.
Proof. Abort.

Lemma proof_of_P1017_entail_wit_2_2_split_goal_2 : P1017_entail_wit_2_2_split_goal_2.
Proof. Abort.

Lemma proof_of_P1017_entail_wit_2_2_split_goal_3 : P1017_entail_wit_2_2_split_goal_3.
Proof. Abort.

Lemma proof_of_P1017_entail_wit_2_2_split_goal_4 : P1017_entail_wit_2_2_split_goal_4.
Proof. Abort.

Lemma proof_of_P1017_entail_wit_2_2_split_goal_5 : P1017_entail_wit_2_2_split_goal_5.
Proof. Abort.

Lemma proof_of_P1017_entail_wit_2_2_split_goal_6 : P1017_entail_wit_2_2_split_goal_6.
Proof. Abort.

Lemma proof_of_P1017_entail_wit_2_2_split_goal_7 : P1017_entail_wit_2_2_split_goal_7.
Proof. Abort.

Lemma proof_of_P1017_entail_wit_2_2_split_goal_8 : P1017_entail_wit_2_2_split_goal_8.
Proof. Abort.

Lemma proof_of_P1017_entail_wit_2_2 : P1017_entail_wit_2_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  prop_apply_p (IntArray.full_Zlength digits 32 (replace_Znth len (Z.rem n_2 base - base) contents)).
  Intros_p Hlength.
  rewrite Zlength_replace_Znth in Hlength.
  assert (Hr : base < Z.rem n_2 base < -base).
  { pose proof (Z.rem_bound_abs n_2 base ltac:(lia)) as Hrem.
    rewrite (Z.abs_neq base ltac:(lia)) in Hrem.
    apply Z.abs_lt in Hrem. lia. }
  pose proof (Z.quot_rem' n_2 base) as He.
  pose proof (step__digit_transition base n n_2 len contents (Z.quot n_2 base + 1) (Z.rem n_2 base - base)
    ltac:(lia) ltac:(lia) ltac:(lia) Hlength ltac:(tauto)
    ltac:(nia) ltac:(lia) ltac:(eassumption) ltac:(eassumption)
    ltac:(eassumption) ltac:(eassumption) ltac:(eassumption)) as Hstep.
  Exists (replace_Znth len (Z.rem n_2 base - base) contents).
  split_pure_spatial; [cancel|].
  split_pures; dump_pre_spatial; tauto.
Qed.

Lemma proof_of_P1017_entail_wit_2_3_split_goal_1 : P1017_entail_wit_2_3_split_goal_1.
Proof. Abort.

Lemma proof_of_P1017_entail_wit_2_3_split_goal_2 : P1017_entail_wit_2_3_split_goal_2.
Proof. Abort.

Lemma proof_of_P1017_entail_wit_2_3_split_goal_3 : P1017_entail_wit_2_3_split_goal_3.
Proof. Abort.

Lemma proof_of_P1017_entail_wit_2_3_split_goal_4 : P1017_entail_wit_2_3_split_goal_4.
Proof. Abort.

Lemma proof_of_P1017_entail_wit_2_3_split_goal_5 : P1017_entail_wit_2_3_split_goal_5.
Proof. Abort.

Lemma proof_of_P1017_entail_wit_2_3_split_goal_6 : P1017_entail_wit_2_3_split_goal_6.
Proof. Abort.

Lemma proof_of_P1017_entail_wit_2_3_split_goal_7 : P1017_entail_wit_2_3_split_goal_7.
Proof. Abort.

Lemma proof_of_P1017_entail_wit_2_3_split_goal_8 : P1017_entail_wit_2_3_split_goal_8.
Proof. Abort.

Lemma proof_of_P1017_entail_wit_2_3 : P1017_entail_wit_2_3.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  prop_apply_p (IntArray.full_Zlength digits 32 (replace_Znth len (Z.rem n_2 base) contents)).
  Intros_p Hlength.
  rewrite Zlength_replace_Znth in Hlength.
  assert (Hr : base < Z.rem n_2 base < -base).
  { pose proof (Z.rem_bound_abs n_2 base ltac:(lia)) as Hrem.
    rewrite (Z.abs_neq base ltac:(lia)) in Hrem.
    apply Z.abs_lt in Hrem. lia. }
  pose proof (Z.quot_rem' n_2 base) as He.
  pose proof (step__digit_transition base n n_2 len contents (Z.quot n_2 base) (Z.rem n_2 base)
    ltac:(lia) ltac:(lia) ltac:(lia) Hlength ltac:(tauto)
    ltac:(nia) ltac:(lia) ltac:(eassumption) ltac:(eassumption)
    ltac:(eassumption) ltac:(eassumption) ltac:(eassumption)) as Hstep.
  Exists (replace_Znth len (Z.rem n_2 base) contents).
  split_pure_spatial; [cancel|].
  split_pures; dump_pre_spatial; tauto.
Qed.

Lemma proof_of_P1017_entail_wit_2_4_split_goal_1 : P1017_entail_wit_2_4_split_goal_1.
Proof. Abort.

Lemma proof_of_P1017_entail_wit_2_4_split_goal_2 : P1017_entail_wit_2_4_split_goal_2.
Proof. Abort.

Lemma proof_of_P1017_entail_wit_2_4_split_goal_3 : P1017_entail_wit_2_4_split_goal_3.
Proof. Abort.

Lemma proof_of_P1017_entail_wit_2_4_split_goal_4 : P1017_entail_wit_2_4_split_goal_4.
Proof. Abort.

Lemma proof_of_P1017_entail_wit_2_4_split_goal_5 : P1017_entail_wit_2_4_split_goal_5.
Proof. Abort.

Lemma proof_of_P1017_entail_wit_2_4_split_goal_6 : P1017_entail_wit_2_4_split_goal_6.
Proof. Abort.

Lemma proof_of_P1017_entail_wit_2_4_split_goal_7 : P1017_entail_wit_2_4_split_goal_7.
Proof. Abort.

Lemma proof_of_P1017_entail_wit_2_4_split_goal_8 : P1017_entail_wit_2_4_split_goal_8.
Proof. Abort.

Lemma proof_of_P1017_entail_wit_2_4 : P1017_entail_wit_2_4.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  prop_apply_p (IntArray.full_Zlength digits 32 (replace_Znth len (Z.rem n_2 base) contents)).
  Intros_p Hlength.
  rewrite Zlength_replace_Znth in Hlength.
  assert (Hr : base < Z.rem n_2 base < -base).
  { pose proof (Z.rem_bound_abs n_2 base ltac:(lia)) as Hrem.
    rewrite (Z.abs_neq base ltac:(lia)) in Hrem.
    apply Z.abs_lt in Hrem. lia. }
  pose proof (Z.quot_rem' n_2 base) as He.
  pose proof (step__digit_transition base n n_2 len contents (Z.quot n_2 base) (Z.rem n_2 base)
    ltac:(lia) ltac:(lia) ltac:(lia) Hlength ltac:(tauto)
    ltac:(nia) ltac:(lia) ltac:(eassumption) ltac:(eassumption)
    ltac:(eassumption) ltac:(eassumption) ltac:(eassumption)) as Hstep.
  Exists (replace_Znth len (Z.rem n_2 base) contents).
  split_pure_spatial; [cancel|].
  split_pures; dump_pre_spatial; tauto.
Qed.

Lemma proof_of_P1017_return_wit_1_split_goal_1 : P1017_return_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_P1017_return_wit_1 : P1017_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength digits 32 contents).
  Intros_p Hcontents.
  Exists contents.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    apply representation_from_exit__final_result; try assumption; try lia.
Qed. 

