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
From SimpleC.EE.LLM_bench.NOIP.y2022.P8865 Require Import plant_goal.
From SimpleC.EE.LLM_bench.NOIP.y2022.P8865 Require Import plant_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2022.P8865.plant_lib.
Local Open Scope sac.

Lemma proof_of_plant_read_return_wit_1_split_goal_spatial : plant_read_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (table + (row * m + col) * sizeof(INT))
    with ((table + row * m * sizeof(INT)) + col * sizeof(INT)) by ring.
  sep_apply_l_atomic (IntArray.missing_i_merge_to_full
    (table + row * m * sizeof(INT)) col m
    (Znth col (Znth row rows Defaults.inhabitant) 0) (Znth row rows Defaults.inhabitant) ltac:(lia)).
  rewrite replace_Znth_Znth.
  change (IntArray2.ElemArray.full (IntArray2.row_addr table m row) m (Znth row rows Defaults.inhabitant) **
    IntArray2.missing_i table row 0 n m rows |-- IntArray2.full table n m rows).
  sep_apply_l_atomic (IntArray2.missing_i_merge_to_full
    table row n m rows (Znth row rows Defaults.inhabitant) ltac:(lia)).
  rewrite replace_Znth_Znth.
  cancel.
Qed.

Lemma proof_of_plant_read_return_wit_1 : plant_read_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_plant_read_return_wit_1_split_goal_spatial.
Qed.

Lemma proof_of_plant_write_return_wit_1_split_goal_spatial : plant_write_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (table + (row * m + col) * sizeof(INT))
    with ((table + row * m * sizeof(INT)) + col * sizeof(INT)) by ring.
  sep_apply_l_atomic (IntArray.missing_i_merge_to_full
    (table + row * m * sizeof(INT)) col m
    (value) (Znth row rows Defaults.inhabitant) ltac:(lia)).
  change (IntArray2.ElemArray.full (IntArray2.row_addr table m row) m (replace_Znth col value (Znth row rows Defaults.inhabitant)) **
    IntArray2.missing_i table row 0 n m rows |-- IntArray2.full table n m (replace_Znth row (replace_Znth col value (Znth row rows Defaults.inhabitant)) rows)).
  sep_apply_l_atomic (IntArray2.missing_i_merge_to_full
    table row n m rows (replace_Znth col value (Znth row rows Defaults.inhabitant)) ltac:(lia)).
  cancel.
Qed.

Lemma proof_of_plant_write_return_wit_1 : plant_write_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_plant_write_return_wit_1_split_goal_spatial.
Qed.

Lemma proof_of_count_patterns_safety_wit_23_split_goal_1 : count_patterns_safety_wit_23_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst retval.
  match goal with |- ?v + 1 <= _ =>
    change (v + 1 <= 2147483647);
    assert (Hbound : 0 <= v <= 999) by (eapply plant_right_neighbor_bound__run_integer_safety; eauto; lia)
  end.
  lia.
Qed.

Lemma proof_of_count_patterns_safety_wit_23_split_goal_2 : count_patterns_safety_wit_23_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst retval.
  match goal with |- _ <= ?v + 1 =>
    change (-2147483648 <= v + 1);
    assert (Hbound : 0 <= v <= 999) by (eapply plant_right_neighbor_bound__run_integer_safety; eauto; lia)
  end.
  lia.
Qed.

Lemma proof_of_count_patterns_safety_wit_23 : count_patterns_safety_wit_23.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_patterns_safety_wit_23_split_goal_1.
  - Goal_apply proof_of_count_patterns_safety_wit_23_split_goal_2.
Qed.

Lemma proof_of_count_patterns_safety_wit_54_split_goal_1 : count_patterns_safety_wit_54_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst retval_2.
  match goal with |- ?v + 1 <= _ =>
    change (v + 1 <= 2147483647);
    assert (Hbound : 0 <= v <= 999) by (eapply plant_down_neighbor_bound__run_integer_safety; eauto; lia)
  end.
  lia.
Qed.

Lemma proof_of_count_patterns_safety_wit_54_split_goal_2 : count_patterns_safety_wit_54_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst retval_2.
  match goal with |- _ <= ?v + 1 =>
    change (-2147483648 <= v + 1);
    assert (Hbound : 0 <= v <= 999) by (eapply plant_down_neighbor_bound__run_integer_safety; eauto; lia)
  end.
  lia.
Qed.

Lemma proof_of_count_patterns_safety_wit_54 : count_patterns_safety_wit_54.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_patterns_safety_wit_54_split_goal_1.
  - Goal_apply proof_of_count_patterns_safety_wit_54_split_goal_2.
Qed.

Lemma proof_of_count_patterns_safety_wit_58_split_goal_1 : count_patterns_safety_wit_58_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst retval.
  match goal with |- ?v + 1 <= _ =>
    change (v + 1 <= 2147483647);
    assert (Hbound : 0 <= v <= 999) by (eapply plant_down_neighbor_bound__run_integer_safety; eauto; lia)
  end.
  lia.
Qed.

Lemma proof_of_count_patterns_safety_wit_58_split_goal_2 : count_patterns_safety_wit_58_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst retval.
  match goal with |- _ <= ?v + 1 =>
    change (-2147483648 <= v + 1);
    assert (Hbound : 0 <= v <= 999) by (eapply plant_down_neighbor_bound__run_integer_safety; eauto; lia)
  end.
  lia.
Qed.

Lemma proof_of_count_patterns_safety_wit_58 : count_patterns_safety_wit_58.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_patterns_safety_wit_58_split_goal_1.
  - Goal_apply proof_of_count_patterns_safety_wit_58_split_goal_2.
Qed.

Lemma proof_of_count_patterns_safety_wit_62_split_goal_1 : count_patterns_safety_wit_62_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst retval.
  match goal with |- ?v + 1 <= _ =>
    change (v + 1 <= 2147483647);
    assert (Hbound : 0 <= v <= 999) by (eapply plant_down_neighbor_bound__run_integer_safety; eauto; lia)
  end.
  lia.
Qed.

Lemma proof_of_count_patterns_safety_wit_62_split_goal_2 : count_patterns_safety_wit_62_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst retval.
  match goal with |- _ <= ?v + 1 =>
    change (-2147483648 <= v + 1);
    assert (Hbound : 0 <= v <= 999) by (eapply plant_down_neighbor_bound__run_integer_safety; eauto; lia)
  end.
  lia.
Qed.

Lemma proof_of_count_patterns_safety_wit_62 : count_patterns_safety_wit_62.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_patterns_safety_wit_62_split_goal_1.
  - Goal_apply proof_of_count_patterns_safety_wit_62_split_goal_2.
Qed.

Lemma proof_of_count_patterns_safety_wit_108_split_goal_1 : count_patterns_safety_wit_108_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : PlantRuns ?g r d n m (-1) _ |- _ =>
    pose proof (completed_right_bound__upper_c_integer_safety g r d n m (i - 2) j Defaults.inhabitant H ltac:(lia) ltac:(lia)) as Hrun
  end.
  assert (Hval : 0 <= retval <= 999) by lia.
  assert (Hupper : 0 <= upper < 998244353) by lia.
  clear - Hval Hupper.
  nia.
Qed.

Lemma proof_of_count_patterns_safety_wit_108_split_goal_2 : count_patterns_safety_wit_108_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : PlantRuns ?g r d n m (-1) _ |- _ =>
    pose proof (completed_right_bound__upper_c_integer_safety g r d n m (i - 2) j Defaults.inhabitant H ltac:(lia) ltac:(lia)) as Hrun
  end.
  assert (Hval : 0 <= retval <= 999) by lia.
  assert (Hupper : 0 <= upper < 998244353) by lia.
  clear - Hval Hupper.
  nia.
Qed.

Lemma proof_of_count_patterns_safety_wit_108 : count_patterns_safety_wit_108.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_patterns_safety_wit_108_split_goal_1.
  - Goal_apply proof_of_count_patterns_safety_wit_108_split_goal_2.
Qed.

Lemma proof_of_count_patterns_safety_wit_113_split_goal_1 : count_patterns_safety_wit_113_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : PlantRuns ?g r d n m (-1) _ |- _ =>
    pose proof (completed_right_bound__upper_c_integer_safety g r d n m i j Defaults.inhabitant H ltac:(lia) ltac:(lia)) as Hrun
  end.
  assert (Hval : 0 <= retval_2 <= 999) by lia.
  assert (Hupper : 0 <= upper < 998244353) by lia.
  match goal with H : PlantRuns ?g r d n m (-1) _ |- _ =>
    pose proof (completed_right_bound__upper_c_integer_safety g r d n m (i - 2) j Defaults.inhabitant H ltac:(lia) ltac:(lia)) as Hold
  end.
  assert (Holdval : 0 <= retval) by lia.
  assert (Hrem : 0 <= Z.rem (upper + retval) 998244353 < 998244353)
    by (apply Z.rem_bound_pos; lia).
  clear - Hval Hrem.
  nia.
Qed.

Lemma proof_of_count_patterns_safety_wit_113_split_goal_2 : count_patterns_safety_wit_113_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : PlantRuns ?g r d n m (-1) _ |- _ =>
    pose proof (completed_right_bound__upper_c_integer_safety g r d n m i j Defaults.inhabitant H ltac:(lia) ltac:(lia)) as Hrun
  end.
  assert (Hval : 0 <= retval_2 <= 999) by lia.
  assert (Hupper : 0 <= upper < 998244353) by lia.
  match goal with H : PlantRuns ?g r d n m (-1) _ |- _ =>
    pose proof (completed_right_bound__upper_c_integer_safety g r d n m (i - 2) j Defaults.inhabitant H ltac:(lia) ltac:(lia)) as Hold
  end.
  assert (Holdval : 0 <= retval) by lia.
  assert (Hrem : 0 <= Z.rem (upper + retval) 998244353 < 998244353)
    by (apply Z.rem_bound_pos; lia).
  clear - Hval Hrem.
  nia.
Qed.

Lemma proof_of_count_patterns_safety_wit_113 : count_patterns_safety_wit_113.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_patterns_safety_wit_113_split_goal_1.
  - Goal_apply proof_of_count_patterns_safety_wit_113_split_goal_2.
Qed.

Lemma proof_of_count_patterns_safety_wit_116_split_goal_1 : count_patterns_safety_wit_116_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : PlantRuns ?g r d n m (-1) _ |- _ =>
    pose proof (completed_right_bound__upper_c_integer_safety g r d n m i j Defaults.inhabitant H ltac:(lia) ltac:(lia)) as Hrun
  end.
  assert (Hval : 0 <= retval <= 999) by lia.
  assert (Hupper : 0 <= upper < 998244353) by lia.
  clear - Hval Hupper.
  nia.
Qed.

Lemma proof_of_count_patterns_safety_wit_116_split_goal_2 : count_patterns_safety_wit_116_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : PlantRuns ?g r d n m (-1) _ |- _ =>
    pose proof (completed_right_bound__upper_c_integer_safety g r d n m i j Defaults.inhabitant H ltac:(lia) ltac:(lia)) as Hrun
  end.
  assert (Hval : 0 <= retval <= 999) by lia.
  assert (Hupper : 0 <= upper < 998244353) by lia.
  clear - Hval Hupper.
  nia.
Qed.

Lemma proof_of_count_patterns_safety_wit_116 : count_patterns_safety_wit_116.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_patterns_safety_wit_116_split_goal_1.
  - Goal_apply proof_of_count_patterns_safety_wit_116_split_goal_2.
Qed.

Lemma proof_of_count_patterns_safety_wit_119_split_goal_1 : count_patterns_safety_wit_119_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : PlantRuns ?g r d n m (-1) _ |- _ =>
    pose proof (completed_right_bound__upper_c_integer_safety g r d n m i j Defaults.inhabitant H ltac:(lia) ltac:(lia)) as Hrun
  end.
  assert (Hval : 0 <= retval <= 999) by lia.
  assert (Hupper : 0 <= upper < 998244353) by lia.
  clear - Hval Hupper.
  nia.
Qed.

Lemma proof_of_count_patterns_safety_wit_119_split_goal_2 : count_patterns_safety_wit_119_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : PlantRuns ?g r d n m (-1) _ |- _ =>
    pose proof (completed_right_bound__upper_c_integer_safety g r d n m i j Defaults.inhabitant H ltac:(lia) ltac:(lia)) as Hrun
  end.
  assert (Hval : 0 <= retval <= 999) by lia.
  assert (Hupper : 0 <= upper < 998244353) by lia.
  clear - Hval Hupper.
  nia.
Qed.

Lemma proof_of_count_patterns_safety_wit_119 : count_patterns_safety_wit_119.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_patterns_safety_wit_119_split_goal_1.
  - Goal_apply proof_of_count_patterns_safety_wit_119_split_goal_2.
Qed.

Lemma proof_of_count_patterns_safety_wit_122_split_goal_1 : count_patterns_safety_wit_122_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst retval_2 retval.
  match goal with H : PlantRuns ?g r d n m (-1) _ |- _ =>
    pose proof (completed_right_bound__upper_c_integer_safety g r d n m i j Defaults.inhabitant H ltac:(lia) ltac:(lia)) as Hcur
  end.
  match goal with H : PlantRuns ?g r d n m (-1) _ |- _ =>
    pose proof (completed_right_bound__upper_c_integer_safety g r d n m (i - 2) j Defaults.inhabitant H ltac:(lia) ltac:(lia)) as Hold
  end.
  clear - Hcur Hold PreH19 PreH20 PreH23 PreH24.
  assert (Hupper : 0 <= Z.rem (upper + Znth j (Znth (i - 2) r Defaults.inhabitant) 0) 998244353 < 998244353) by (apply Z.rem_bound_pos; lia).
  assert (Hpair : 0 <= Z.rem ((Z.rem (upper + Znth j (Znth (i - 2) r Defaults.inhabitant) 0) 998244353) * (Znth j (Znth i r Defaults.inhabitant) 0)) 998244353 < 998244353).
  { apply Z.rem_bound_pos; [apply Z.mul_nonneg_nonneg; lia | lia]. }
  lia.
Qed.

Lemma proof_of_count_patterns_safety_wit_122_split_goal_2 : count_patterns_safety_wit_122_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst retval_2 retval.
  match goal with H : PlantRuns ?g r d n m (-1) _ |- _ =>
    pose proof (completed_right_bound__upper_c_integer_safety g r d n m i j Defaults.inhabitant H ltac:(lia) ltac:(lia)) as Hcur
  end.
  match goal with H : PlantRuns ?g r d n m (-1) _ |- _ =>
    pose proof (completed_right_bound__upper_c_integer_safety g r d n m (i - 2) j Defaults.inhabitant H ltac:(lia) ltac:(lia)) as Hold
  end.
  clear - Hcur Hold PreH19 PreH20 PreH23 PreH24.
  assert (Hupper : 0 <= Z.rem (upper + Znth j (Znth (i - 2) r Defaults.inhabitant) 0) 998244353 < 998244353) by (apply Z.rem_bound_pos; lia).
  assert (Hpair : 0 <= Z.rem ((Z.rem (upper + Znth j (Znth (i - 2) r Defaults.inhabitant) 0) 998244353) * (Znth j (Znth i r Defaults.inhabitant) 0)) 998244353 < 998244353).
  { apply Z.rem_bound_pos; [apply Z.mul_nonneg_nonneg; lia | lia]. }
  lia.
Qed.

Lemma proof_of_count_patterns_safety_wit_122 : count_patterns_safety_wit_122.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_patterns_safety_wit_122_split_goal_1.
  - Goal_apply proof_of_count_patterns_safety_wit_122_split_goal_2.
Qed.

Lemma proof_of_count_patterns_safety_wit_125_split_goal_1 : count_patterns_safety_wit_125_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst retval.
  match goal with H : PlantRuns ?g r d n m (-1) _ |- _ =>
    pose proof (completed_right_bound__upper_c_integer_safety g r d n m i j Defaults.inhabitant H ltac:(lia) ltac:(lia)) as Hcur
  end.
  clear - Hcur PreH17 PreH18 PreH21 PreH22.
  assert (Hpair : 0 <= Z.rem ((upper) * (Znth j (Znth i r Defaults.inhabitant) 0)) 998244353 < 998244353).
  { apply Z.rem_bound_pos; [apply Z.mul_nonneg_nonneg; lia | lia]. }
  lia.
Qed.

Lemma proof_of_count_patterns_safety_wit_125_split_goal_2 : count_patterns_safety_wit_125_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst retval.
  match goal with H : PlantRuns ?g r d n m (-1) _ |- _ =>
    pose proof (completed_right_bound__upper_c_integer_safety g r d n m i j Defaults.inhabitant H ltac:(lia) ltac:(lia)) as Hcur
  end.
  clear - Hcur PreH17 PreH18 PreH21 PreH22.
  assert (Hpair : 0 <= Z.rem ((upper) * (Znth j (Znth i r Defaults.inhabitant) 0)) 998244353 < 998244353).
  { apply Z.rem_bound_pos; [apply Z.mul_nonneg_nonneg; lia | lia]. }
  lia.
Qed.

Lemma proof_of_count_patterns_safety_wit_125 : count_patterns_safety_wit_125.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_patterns_safety_wit_125_split_goal_1.
  - Goal_apply proof_of_count_patterns_safety_wit_125_split_goal_2.
Qed.

Lemma proof_of_count_patterns_safety_wit_128_split_goal_1 : count_patterns_safety_wit_128_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst retval.
  match goal with H : PlantRuns ?g r d n m (-1) _ |- _ =>
    pose proof (completed_right_bound__upper_c_integer_safety g r d n m i j Defaults.inhabitant H ltac:(lia) ltac:(lia)) as Hcur
  end.
  clear - Hcur PreH18 PreH19 PreH22 PreH23.
  assert (Hpair : 0 <= Z.rem ((upper) * (Znth j (Znth i r Defaults.inhabitant) 0)) 998244353 < 998244353).
  { apply Z.rem_bound_pos; [apply Z.mul_nonneg_nonneg; lia | lia]. }
  lia.
Qed.

Lemma proof_of_count_patterns_safety_wit_128_split_goal_2 : count_patterns_safety_wit_128_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst retval.
  match goal with H : PlantRuns ?g r d n m (-1) _ |- _ =>
    pose proof (completed_right_bound__upper_c_integer_safety g r d n m i j Defaults.inhabitant H ltac:(lia) ltac:(lia)) as Hcur
  end.
  clear - Hcur PreH18 PreH19 PreH22 PreH23.
  assert (Hpair : 0 <= Z.rem ((upper) * (Znth j (Znth i r Defaults.inhabitant) 0)) 998244353 < 998244353).
  { apply Z.rem_bound_pos; [apply Z.mul_nonneg_nonneg; lia | lia]. }
  lia.
Qed.

Lemma proof_of_count_patterns_safety_wit_128 : count_patterns_safety_wit_128.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_patterns_safety_wit_128_split_goal_1.
  - Goal_apply proof_of_count_patterns_safety_wit_128_split_goal_2.
Qed.

Lemma proof_of_count_patterns_safety_wit_131_split_goal_1 : count_patterns_safety_wit_131_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst retval.
  subst retval_2.
  subst retval_3.
  assert (Hcurrent :
    0 <= Znth j (Znth i r Defaults.inhabitant) 0 <= m - 1 /\
    0 <= Znth j (Znth i d Defaults.inhabitant) 0 <= n - 1).
  { eapply PlantRuns_read_bounds__f_integer_safety; eauto; lia. }
  destruct Hcurrent as [Hright Hdown].
  assert (Hprevious :
    0 <= Znth j (Znth (i - 2) r Defaults.inhabitant) 0 <= m - 1 /\
    0 <= Znth j (Znth (i - 2) d Defaults.inhabitant) 0 <= n - 1).
  { eapply PlantRuns_read_bounds__f_integer_safety; eauto; lia. }
  destruct Hprevious as [Hprevious_right Hprevious_down].
  clear - Hright Hdown Hprevious_right Hprevious_down PreH9 PreH11 PreH22 PreH23 PreH24 PreH25.
  pose proof (Z.rem_bound_pos
    (upper + Znth j (Znth (i - 2) r Defaults.inhabitant) 0)
    998244353 (Z.add_nonneg_nonneg _ _ PreH24 (proj1 Hprevious_right)) ltac:(lia)) as Hupper_rem.
  pose proof (Z.rem_bound_pos
    (Z.rem (upper + Znth j (Znth (i - 2) r Defaults.inhabitant) 0) 998244353 *
      Znth j (Znth i r Defaults.inhabitant) 0)
    998244353 ltac:(apply Z.mul_nonneg_nonneg; lia) ltac:(lia)) as Hpair_rem.
  nia.
Qed.

Lemma proof_of_count_patterns_safety_wit_131_split_goal_2 : count_patterns_safety_wit_131_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst retval.
  subst retval_2.
  subst retval_3.
  assert (Hcurrent :
    0 <= Znth j (Znth i r Defaults.inhabitant) 0 <= m - 1 /\
    0 <= Znth j (Znth i d Defaults.inhabitant) 0 <= n - 1).
  { eapply PlantRuns_read_bounds__f_integer_safety; eauto; lia. }
  destruct Hcurrent as [Hright Hdown].
  assert (Hprevious :
    0 <= Znth j (Znth (i - 2) r Defaults.inhabitant) 0 <= m - 1 /\
    0 <= Znth j (Znth (i - 2) d Defaults.inhabitant) 0 <= n - 1).
  { eapply PlantRuns_read_bounds__f_integer_safety; eauto; lia. }
  destruct Hprevious as [Hprevious_right Hprevious_down].
  clear - Hright Hdown Hprevious_right Hprevious_down PreH9 PreH11 PreH22 PreH23 PreH24 PreH25.
  pose proof (Z.rem_bound_pos
    (upper + Znth j (Znth (i - 2) r Defaults.inhabitant) 0)
    998244353 (Z.add_nonneg_nonneg _ _ PreH24 (proj1 Hprevious_right)) ltac:(lia)) as Hupper_rem.
  pose proof (Z.rem_bound_pos
    (Z.rem (upper + Znth j (Znth (i - 2) r Defaults.inhabitant) 0) 998244353 *
      Znth j (Znth i r Defaults.inhabitant) 0)
    998244353 ltac:(apply Z.mul_nonneg_nonneg; lia) ltac:(lia)) as Hpair_rem.
  nia.
Qed.

Lemma proof_of_count_patterns_safety_wit_131 : count_patterns_safety_wit_131.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_patterns_safety_wit_131_split_goal_1.
  - Goal_apply proof_of_count_patterns_safety_wit_131_split_goal_2.
Qed.

Lemma proof_of_count_patterns_safety_wit_132_split_goal_1 : count_patterns_safety_wit_132_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst retval.
  subst retval_2.
  subst retval_3.
  assert (Hcurrent :
    0 <= Znth j (Znth i r Defaults.inhabitant) 0 <= m - 1 /\
    0 <= Znth j (Znth i d Defaults.inhabitant) 0 <= n - 1).
  { eapply PlantRuns_read_bounds__f_integer_safety; eauto; lia. }
  destruct Hcurrent as [Hright Hdown].
  assert (Hprevious :
    0 <= Znth j (Znth (i - 2) r Defaults.inhabitant) 0 <= m - 1 /\
    0 <= Znth j (Znth (i - 2) d Defaults.inhabitant) 0 <= n - 1).
  { eapply PlantRuns_read_bounds__f_integer_safety; eauto; lia. }
  destruct Hprevious as [Hprevious_right Hprevious_down].
  clear - Hright Hdown Hprevious_right Hprevious_down PreH9 PreH11 PreH22 PreH23 PreH24 PreH25.
  pose proof (Z.rem_bound_pos
    (upper + Znth j (Znth (i - 2) r Defaults.inhabitant) 0)
    998244353 (Z.add_nonneg_nonneg _ _ PreH24 (proj1 Hprevious_right)) ltac:(lia)) as Hupper_rem.
  pose proof (Z.rem_bound_pos
    (Z.rem (upper + Znth j (Znth (i - 2) r Defaults.inhabitant) 0) 998244353 *
      Znth j (Znth i r Defaults.inhabitant) 0)
    998244353 ltac:(apply Z.mul_nonneg_nonneg; lia) ltac:(lia)) as Hpair_rem.
  nia.
Qed.

Lemma proof_of_count_patterns_safety_wit_132_split_goal_2 : count_patterns_safety_wit_132_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst retval.
  subst retval_2.
  subst retval_3.
  assert (Hcurrent :
    0 <= Znth j (Znth i r Defaults.inhabitant) 0 <= m - 1 /\
    0 <= Znth j (Znth i d Defaults.inhabitant) 0 <= n - 1).
  { eapply PlantRuns_read_bounds__f_integer_safety; eauto; lia. }
  destruct Hcurrent as [Hright Hdown].
  assert (Hprevious :
    0 <= Znth j (Znth (i - 2) r Defaults.inhabitant) 0 <= m - 1 /\
    0 <= Znth j (Znth (i - 2) d Defaults.inhabitant) 0 <= n - 1).
  { eapply PlantRuns_read_bounds__f_integer_safety; eauto; lia. }
  destruct Hprevious as [Hprevious_right Hprevious_down].
  clear - Hright Hdown Hprevious_right Hprevious_down PreH9 PreH11 PreH22 PreH23 PreH24 PreH25.
  pose proof (Z.rem_bound_pos
    (upper + Znth j (Znth (i - 2) r Defaults.inhabitant) 0)
    998244353 (Z.add_nonneg_nonneg _ _ PreH24 (proj1 Hprevious_right)) ltac:(lia)) as Hupper_rem.
  pose proof (Z.rem_bound_pos
    (Z.rem (upper + Znth j (Znth (i - 2) r Defaults.inhabitant) 0) 998244353 *
      Znth j (Znth i r Defaults.inhabitant) 0)
    998244353 ltac:(apply Z.mul_nonneg_nonneg; lia) ltac:(lia)) as Hpair_rem.
  nia.
Qed.

Lemma proof_of_count_patterns_safety_wit_132 : count_patterns_safety_wit_132.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_patterns_safety_wit_132_split_goal_1.
  - Goal_apply proof_of_count_patterns_safety_wit_132_split_goal_2.
Qed.

Lemma proof_of_count_patterns_safety_wit_135_split_goal_1 : count_patterns_safety_wit_135_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst retval.
  subst retval_2.
  assert (Hcurrent :
    0 <= Znth j (Znth i r Defaults.inhabitant) 0 <= m - 1 /\
    0 <= Znth j (Znth i d Defaults.inhabitant) 0 <= n - 1).
  { eapply PlantRuns_read_bounds__f_integer_safety; eauto; lia. }
  destruct Hcurrent as [Hright Hdown].
  clear - Hright Hdown PreH7 PreH9 PreH20 PreH21 PreH22 PreH23.
  pose proof (Z.rem_bound_pos
    (upper * Znth j (Znth i r Defaults.inhabitant) 0)
    998244353 ltac:(apply Z.mul_nonneg_nonneg; lia) ltac:(lia)) as Hpair_rem.
  nia.
Qed.

Lemma proof_of_count_patterns_safety_wit_135_split_goal_2 : count_patterns_safety_wit_135_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst retval.
  subst retval_2.
  assert (Hcurrent :
    0 <= Znth j (Znth i r Defaults.inhabitant) 0 <= m - 1 /\
    0 <= Znth j (Znth i d Defaults.inhabitant) 0 <= n - 1).
  { eapply PlantRuns_read_bounds__f_integer_safety; eauto; lia. }
  destruct Hcurrent as [Hright Hdown].
  clear - Hright Hdown PreH7 PreH9 PreH20 PreH21 PreH22 PreH23.
  pose proof (Z.rem_bound_pos
    (upper * Znth j (Znth i r Defaults.inhabitant) 0)
    998244353 ltac:(apply Z.mul_nonneg_nonneg; lia) ltac:(lia)) as Hpair_rem.
  nia.
Qed.

Lemma proof_of_count_patterns_safety_wit_135 : count_patterns_safety_wit_135.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_patterns_safety_wit_135_split_goal_1.
  - Goal_apply proof_of_count_patterns_safety_wit_135_split_goal_2.
Qed.

Lemma proof_of_count_patterns_safety_wit_136_split_goal_1 : count_patterns_safety_wit_136_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst retval.
  subst retval_2.
  assert (Hcurrent :
    0 <= Znth j (Znth i r Defaults.inhabitant) 0 <= m - 1 /\
    0 <= Znth j (Znth i d Defaults.inhabitant) 0 <= n - 1).
  { eapply PlantRuns_read_bounds__f_integer_safety; eauto; lia. }
  destruct Hcurrent as [Hright Hdown].
  clear - Hright Hdown PreH7 PreH9 PreH20 PreH21 PreH22 PreH23.
  pose proof (Z.rem_bound_pos
    (upper * Znth j (Znth i r Defaults.inhabitant) 0)
    998244353 ltac:(apply Z.mul_nonneg_nonneg; lia) ltac:(lia)) as Hpair_rem.
  nia.
Qed.

Lemma proof_of_count_patterns_safety_wit_136_split_goal_2 : count_patterns_safety_wit_136_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst retval.
  subst retval_2.
  assert (Hcurrent :
    0 <= Znth j (Znth i r Defaults.inhabitant) 0 <= m - 1 /\
    0 <= Znth j (Znth i d Defaults.inhabitant) 0 <= n - 1).
  { eapply PlantRuns_read_bounds__f_integer_safety; eauto; lia. }
  destruct Hcurrent as [Hright Hdown].
  clear - Hright Hdown PreH7 PreH9 PreH20 PreH21 PreH22 PreH23.
  pose proof (Z.rem_bound_pos
    (upper * Znth j (Znth i r Defaults.inhabitant) 0)
    998244353 ltac:(apply Z.mul_nonneg_nonneg; lia) ltac:(lia)) as Hpair_rem.
  nia.
Qed.

Lemma proof_of_count_patterns_safety_wit_136 : count_patterns_safety_wit_136.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_patterns_safety_wit_136_split_goal_1.
  - Goal_apply proof_of_count_patterns_safety_wit_136_split_goal_2.
Qed.

Lemma proof_of_count_patterns_safety_wit_139_split_goal_1 : count_patterns_safety_wit_139_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst retval.
  subst retval_2.
  assert (Hcurrent :
    0 <= Znth j (Znth i r Defaults.inhabitant) 0 <= m - 1 /\
    0 <= Znth j (Znth i d Defaults.inhabitant) 0 <= n - 1).
  { eapply PlantRuns_read_bounds__f_integer_safety; eauto; lia. }
  destruct Hcurrent as [Hright Hdown].
  clear - Hright Hdown PreH8 PreH10 PreH21 PreH22 PreH23 PreH24.
  pose proof (Z.rem_bound_pos
    (upper * Znth j (Znth i r Defaults.inhabitant) 0)
    998244353 ltac:(apply Z.mul_nonneg_nonneg; lia) ltac:(lia)) as Hpair_rem.
  nia.
Qed.

Lemma proof_of_count_patterns_safety_wit_139_split_goal_2 : count_patterns_safety_wit_139_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst retval.
  subst retval_2.
  assert (Hcurrent :
    0 <= Znth j (Znth i r Defaults.inhabitant) 0 <= m - 1 /\
    0 <= Znth j (Znth i d Defaults.inhabitant) 0 <= n - 1).
  { eapply PlantRuns_read_bounds__f_integer_safety; eauto; lia. }
  destruct Hcurrent as [Hright Hdown].
  clear - Hright Hdown PreH8 PreH10 PreH21 PreH22 PreH23 PreH24.
  pose proof (Z.rem_bound_pos
    (upper * Znth j (Znth i r Defaults.inhabitant) 0)
    998244353 ltac:(apply Z.mul_nonneg_nonneg; lia) ltac:(lia)) as Hpair_rem.
  nia.
Qed.

Lemma proof_of_count_patterns_safety_wit_139 : count_patterns_safety_wit_139.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_patterns_safety_wit_139_split_goal_1.
  - Goal_apply proof_of_count_patterns_safety_wit_139_split_goal_2.
Qed.

Lemma proof_of_count_patterns_safety_wit_140_split_goal_1 : count_patterns_safety_wit_140_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst retval.
  subst retval_2.
  assert (Hcurrent :
    0 <= Znth j (Znth i r Defaults.inhabitant) 0 <= m - 1 /\
    0 <= Znth j (Znth i d Defaults.inhabitant) 0 <= n - 1).
  { eapply PlantRuns_read_bounds__f_integer_safety; eauto; lia. }
  destruct Hcurrent as [Hright Hdown].
  clear - Hright Hdown PreH8 PreH10 PreH21 PreH22 PreH23 PreH24.
  pose proof (Z.rem_bound_pos
    (upper * Znth j (Znth i r Defaults.inhabitant) 0)
    998244353 ltac:(apply Z.mul_nonneg_nonneg; lia) ltac:(lia)) as Hpair_rem.
  nia.
Qed.

Lemma proof_of_count_patterns_safety_wit_140_split_goal_2 : count_patterns_safety_wit_140_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst retval.
  subst retval_2.
  assert (Hcurrent :
    0 <= Znth j (Znth i r Defaults.inhabitant) 0 <= m - 1 /\
    0 <= Znth j (Znth i d Defaults.inhabitant) 0 <= n - 1).
  { eapply PlantRuns_read_bounds__f_integer_safety; eauto; lia. }
  destruct Hcurrent as [Hright Hdown].
  clear - Hright Hdown PreH8 PreH10 PreH21 PreH22 PreH23 PreH24.
  pose proof (Z.rem_bound_pos
    (upper * Znth j (Znth i r Defaults.inhabitant) 0)
    998244353 ltac:(apply Z.mul_nonneg_nonneg; lia) ltac:(lia)) as Hpair_rem.
  nia.
Qed.

Lemma proof_of_count_patterns_safety_wit_140 : count_patterns_safety_wit_140.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_patterns_safety_wit_140_split_goal_1.
  - Goal_apply proof_of_count_patterns_safety_wit_140_split_goal_2.
Qed.

Lemma proof_of_count_patterns_entail_wit_1_split_goal_1 : count_patterns_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply PlantRuns_initial__loop_handoffs; eauto.
Qed.

Lemma proof_of_count_patterns_entail_wit_1 : count_patterns_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_patterns_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_count_patterns_entail_wit_2_split_goal_1 : count_patterns_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intros; nia.
Qed.

Lemma proof_of_count_patterns_entail_wit_2_split_goal_2 : count_patterns_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intros; split; nia.
Qed.

Lemma proof_of_count_patterns_entail_wit_2_split_goal_3 : count_patterns_entail_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intros; split; nia.
Qed.

Lemma proof_of_count_patterns_entail_wit_2 : count_patterns_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_patterns_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_count_patterns_entail_wit_2_split_goal_2.
  - Goal_apply proof_of_count_patterns_entail_wit_2_split_goal_3.
Qed.

Lemma proof_of_count_patterns_entail_wit_3_split_goal_1 : count_patterns_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply PlantRuns_row_exit__loop_handoffs; eauto.
Qed.

Lemma proof_of_count_patterns_entail_wit_3 : count_patterns_entail_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_patterns_entail_wit_3_split_goal_1.
Qed.

Lemma proof_of_count_patterns_entail_wit_4_1_split_goal_1 : count_patterns_entail_wit_4_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  subst retval retval_2.
  set (g := PlantGardenRows bytes n m) in *.
  pose proof PreH23 as Hrun.
  destruct Hrun as [Hr [Hd [Hshape Hobs]]].
  pose proof (Hshape i ltac:(lia)) as [Hri Hdi].
  pose proof (Plant_layout_read__runs_extend bytes g n m i j (@nil Z) PreH22
    ltac:(lia) ltac:(lia)) as L0.
  assert (C0 : Znth j (Znth i g (@nil Z)) 0 = 48).
  { rewrite L0. replace ((m+1)*i+j) with (i*(m+1)+j) by ring. exact PreH7. }
  pose proof (Plant_layout_read__runs_extend bytes g n m i (j+1) (@nil Z) PreH22
    ltac:(lia) ltac:(lia)) as Lr.
  assert (Cr : Znth (j+1) (Znth i g (@nil Z)) 0 = 48).
  { rewrite Lr. replace ((m+1)*i+(j+1)) with (i*(m+1)+(j+1)) by ring. exact PreH5. }
  pose proof (Hobs i (j+1) ltac:(lia) ltac:(lia)
    ltac:(right; split; lia)) as [Robs _].
  assert (R : Znth (j+1) (Znth i r (@nil Z)) 0 + 1 = PlantRight g m i j).
  { rewrite Robs. symmetry. apply PlantRight_open_step__runs_extend; try assumption; lia. }
  pose proof (Plant_layout_read__runs_extend bytes g n m (i+1) j (@nil Z) PreH22
    ltac:(lia) ltac:(lia)) as Ld.
  assert (Cdown : Znth j (Znth (i+1) g (@nil Z)) 0 = 48).
  { rewrite Ld. replace ((m+1)*(i+1)+j) with ((i+1)*(m+1)+j) by ring. exact PreH2. }
  pose proof (Hobs (i+1) j ltac:(lia) ltac:(lia)
    ltac:(left; lia)) as [_ [Dobs _]].
  assert (D : Znth j (Znth (i+1) d (@nil Z)) 0 + 1 = PlantDown g n i j).
  { rewrite Dobs. symmetry. apply PlantDown_open_step__runs_extend; try assumption; lia. }
  rewrite (Plant_right_after_zero__runs_extend r n m i j Defaults.inhabitant) by lia.
  rewrite (Plant_down_after_zero__runs_extend d n i j Defaults.inhabitant) by lia.
  rewrite (Plant_write_twice__runs_extend r n i j _ Defaults.inhabitant) by lia.
  rewrite (Plant_write_twice__runs_extend d n i j _ Defaults.inhabitant) by lia.
  eapply PlantRuns_write_cell__runs_extend.
  - exact PreH23.
  - lia.
  - lia.
  - lia.
  - exact R.
  - exact D.
  - pose proof (PlantRight_bounds__runs_extend g m i j ltac:(lia)) as Br.
    rewrite <- R in Br. exact Br.
  - pose proof (PlantDown_bounds__runs_extend g n i j ltac:(lia)) as Bd.
    rewrite <- D in Bd. exact Bd.
Qed.

Lemma proof_of_count_patterns_entail_wit_4_1 : count_patterns_entail_wit_4_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_patterns_entail_wit_4_1_split_goal_1.
Qed.

Lemma proof_of_count_patterns_entail_wit_4_2_split_goal_1 : count_patterns_entail_wit_4_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  subst retval.
  set (g := PlantGardenRows bytes n m) in *.
  pose proof PreH21 as Hrun.
  destruct Hrun as [Hr [Hd [Hshape Hobs]]].
  pose proof (Hshape i ltac:(lia)) as [Hri Hdi].
  pose proof (Plant_layout_read__runs_extend bytes g n m i j (@nil Z) PreH20
    ltac:(lia) ltac:(lia)) as L0.
  assert (C0 : Znth j (Znth i g (@nil Z)) 0 = 48).
  { rewrite L0. replace ((m+1)*i+j) with (i*(m+1)+j) by ring. exact PreH5. }
  assert (R : 0 = PlantRight g m i j).
  { symmetry. apply PlantRight_zero__runs_extend. left. lia. }
  pose proof (Plant_layout_read__runs_extend bytes g n m (i+1) j (@nil Z) PreH20
    ltac:(lia) ltac:(lia)) as Ld.
  assert (Cdown : Znth j (Znth (i+1) g (@nil Z)) 0 = 48).
  { rewrite Ld. replace ((m+1)*(i+1)+j) with ((i+1)*(m+1)+j) by ring. exact PreH2. }
  pose proof (Hobs (i+1) j ltac:(lia) ltac:(lia)
    ltac:(left; lia)) as [_ [Dobs _]].
  assert (D : Znth j (Znth (i+1) d (@nil Z)) 0 + 1 = PlantDown g n i j).
  { rewrite Dobs. symmetry. apply PlantDown_open_step__runs_extend; try assumption; lia. }
  rewrite (Plant_down_after_zero__runs_extend d n i j Defaults.inhabitant) by lia.
  rewrite (Plant_write_twice__runs_extend d n i j _ Defaults.inhabitant) by lia.
  eapply PlantRuns_write_cell__runs_extend.
  - exact PreH21.
  - lia.
  - lia.
  - lia.
  - exact R.
  - exact D.
  - pose proof (PlantRight_bounds__runs_extend g m i j ltac:(lia)) as Br.
    rewrite <- R in Br. exact Br.
  - pose proof (PlantDown_bounds__runs_extend g n i j ltac:(lia)) as Bd.
    rewrite <- D in Bd. exact Bd.
Qed.

Lemma proof_of_count_patterns_entail_wit_4_2 : count_patterns_entail_wit_4_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_patterns_entail_wit_4_2_split_goal_1.
Qed.

Lemma proof_of_count_patterns_entail_wit_4_3_split_goal_1 : count_patterns_entail_wit_4_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  subst retval.
  set (g := PlantGardenRows bytes n m) in *.
  pose proof PreH22 as Hrun.
  destruct Hrun as [Hr [Hd [Hshape Hobs]]].
  pose proof (Hshape i ltac:(lia)) as [Hri Hdi].
  pose proof (Plant_layout_read__runs_extend bytes g n m i j (@nil Z) PreH21
    ltac:(lia) ltac:(lia)) as L0.
  assert (C0 : Znth j (Znth i g (@nil Z)) 0 = 48).
  { rewrite L0. replace ((m+1)*i+j) with (i*(m+1)+j) by ring. exact PreH6. }
  assert (R : 0 = PlantRight g m i j).
  { symmetry. apply PlantRight_zero__runs_extend. right.
    pose proof (Plant_layout_read__runs_extend bytes g n m i (j+1) (@nil Z) PreH21
      ltac:(lia) ltac:(lia)) as Lr.
    rewrite Lr. replace ((m+1)*i+(j+1)) with (i*(m+1)+(j+1)) by ring. exact PreH4. }
  pose proof (Plant_layout_read__runs_extend bytes g n m (i+1) j (@nil Z) PreH21
    ltac:(lia) ltac:(lia)) as Ld.
  assert (Cdown : Znth j (Znth (i+1) g (@nil Z)) 0 = 48).
  { rewrite Ld. replace ((m+1)*(i+1)+j) with ((i+1)*(m+1)+j) by ring. exact PreH2. }
  pose proof (Hobs (i+1) j ltac:(lia) ltac:(lia)
    ltac:(left; lia)) as [_ [Dobs _]].
  assert (D : Znth j (Znth (i+1) d (@nil Z)) 0 + 1 = PlantDown g n i j).
  { rewrite Dobs. symmetry. apply PlantDown_open_step__runs_extend; try assumption; lia. }
  rewrite (Plant_down_after_zero__runs_extend d n i j Defaults.inhabitant) by lia.
  rewrite (Plant_write_twice__runs_extend d n i j _ Defaults.inhabitant) by lia.
  eapply PlantRuns_write_cell__runs_extend.
  - exact PreH22.
  - lia.
  - lia.
  - lia.
  - exact R.
  - exact D.
  - pose proof (PlantRight_bounds__runs_extend g m i j ltac:(lia)) as Br.
    rewrite <- R in Br. exact Br.
  - pose proof (PlantDown_bounds__runs_extend g n i j ltac:(lia)) as Bd.
    rewrite <- D in Bd. exact Bd.
Qed.

Lemma proof_of_count_patterns_entail_wit_4_3 : count_patterns_entail_wit_4_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_patterns_entail_wit_4_3_split_goal_1.
Qed.

Lemma proof_of_count_patterns_entail_wit_4_4_split_goal_1 : count_patterns_entail_wit_4_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply PlantRuns_write_zero_cell__runs_zero; [eassumption|lia|lia|lia| |].
  - apply PlantRight_zero__runs_zero. right; right. rewrite (Plant_layout_read__runs_zero bytes (PlantGardenRows bytes n m) n m i (j+1)) by (assumption || lia). replace ((m+1)*i+(j+1)) with (i*(m+1)+(j+1)) by ring. assumption.
  - apply PlantDown_zero__runs_zero. right; left; lia.
Qed.

Lemma proof_of_count_patterns_entail_wit_4_4 : count_patterns_entail_wit_4_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_patterns_entail_wit_4_4_split_goal_1.
Qed.

Lemma proof_of_count_patterns_entail_wit_4_5_split_goal_1 : count_patterns_entail_wit_4_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply PlantRuns_write_zero_cell__runs_zero; [eassumption|lia|lia|lia| |].
  - apply PlantRight_zero__runs_zero. right; left; lia.
  - apply PlantDown_zero__runs_zero. right; left; lia.
Qed.

Lemma proof_of_count_patterns_entail_wit_4_5 : count_patterns_entail_wit_4_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_patterns_entail_wit_4_5_split_goal_1.
Qed.

Lemma proof_of_count_patterns_entail_wit_4_6_split_goal_1 : count_patterns_entail_wit_4_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  subst retval.
  set (g := PlantGardenRows bytes n m) in *.
  pose proof PreH21 as Hrun.
  destruct Hrun as [Hr [Hd [Hshape Hobs]]].
  pose proof (Hshape i ltac:(lia)) as [Hri Hdi].
  pose proof (Plant_layout_read__runs_extend bytes g n m i j (@nil Z) PreH20
    ltac:(lia) ltac:(lia)) as L0.
  assert (C0 : Znth j (Znth i g (@nil Z)) 0 = 48).
  { rewrite L0. replace ((m+1)*i+j) with (i*(m+1)+j) by ring. exact PreH5. }
  pose proof (Plant_layout_read__runs_extend bytes g n m i (j+1) (@nil Z) PreH20
    ltac:(lia) ltac:(lia)) as Lr.
  assert (Cr : Znth (j+1) (Znth i g (@nil Z)) 0 = 48).
  { rewrite Lr. replace ((m+1)*i+(j+1)) with (i*(m+1)+(j+1)) by ring. exact PreH3. }
  pose proof (Hobs i (j+1) ltac:(lia) ltac:(lia)
    ltac:(right; split; lia)) as [Robs _].
  assert (R : Znth (j+1) (Znth i r (@nil Z)) 0 + 1 = PlantRight g m i j).
  { rewrite Robs. symmetry. apply PlantRight_open_step__runs_extend; try assumption; lia. }
  assert (D : 0 = PlantDown g n i j).
  { symmetry. apply PlantDown_zero__runs_extend. left. lia. }
  rewrite (Plant_right_after_zero__runs_extend r n m i j Defaults.inhabitant) by lia.
  rewrite (Plant_write_twice__runs_extend r n i j _ Defaults.inhabitant) by lia.
  eapply PlantRuns_write_cell__runs_extend.
  - exact PreH21.
  - lia.
  - lia.
  - lia.
  - exact R.
  - exact D.
  - pose proof (PlantRight_bounds__runs_extend g m i j ltac:(lia)) as Br.
    rewrite <- R in Br. exact Br.
  - pose proof (PlantDown_bounds__runs_extend g n i j ltac:(lia)) as Bd.
    rewrite <- D in Bd. exact Bd.
Qed.

Lemma proof_of_count_patterns_entail_wit_4_6 : count_patterns_entail_wit_4_6.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_patterns_entail_wit_4_6_split_goal_1.
Qed.

Lemma proof_of_count_patterns_entail_wit_4_7_split_goal_1 : count_patterns_entail_wit_4_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  subst retval.
  set (g := PlantGardenRows bytes n m) in *.
  pose proof PreH22 as Hrun.
  destruct Hrun as [Hr [Hd [Hshape Hobs]]].
  pose proof (Hshape i ltac:(lia)) as [Hri Hdi].
  pose proof (Plant_layout_read__runs_extend bytes g n m i j (@nil Z) PreH21
    ltac:(lia) ltac:(lia)) as L0.
  assert (C0 : Znth j (Znth i g (@nil Z)) 0 = 48).
  { rewrite L0. replace ((m+1)*i+j) with (i*(m+1)+j) by ring. exact PreH6. }
  pose proof (Plant_layout_read__runs_extend bytes g n m i (j+1) (@nil Z) PreH21
    ltac:(lia) ltac:(lia)) as Lr.
  assert (Cr : Znth (j+1) (Znth i g (@nil Z)) 0 = 48).
  { rewrite Lr. replace ((m+1)*i+(j+1)) with (i*(m+1)+(j+1)) by ring. exact PreH4. }
  pose proof (Hobs i (j+1) ltac:(lia) ltac:(lia)
    ltac:(right; split; lia)) as [Robs _].
  assert (R : Znth (j+1) (Znth i r (@nil Z)) 0 + 1 = PlantRight g m i j).
  { rewrite Robs. symmetry. apply PlantRight_open_step__runs_extend; try assumption; lia. }
  assert (D : 0 = PlantDown g n i j).
  { symmetry. apply PlantDown_zero__runs_extend. right.
    pose proof (Plant_layout_read__runs_extend bytes g n m (i+1) j (@nil Z) PreH21
      ltac:(lia) ltac:(lia)) as Ld.
    rewrite Ld. replace ((m+1)*(i+1)+j) with ((i+1)*(m+1)+j) by ring. exact PreH1. }
  rewrite (Plant_right_after_zero__runs_extend r n m i j Defaults.inhabitant) by lia.
  rewrite (Plant_write_twice__runs_extend r n i j _ Defaults.inhabitant) by lia.
  eapply PlantRuns_write_cell__runs_extend.
  - exact PreH22.
  - lia.
  - lia.
  - lia.
  - exact R.
  - exact D.
  - pose proof (PlantRight_bounds__runs_extend g m i j ltac:(lia)) as Br.
    rewrite <- R in Br. exact Br.
  - pose proof (PlantDown_bounds__runs_extend g n i j ltac:(lia)) as Bd.
    rewrite <- D in Bd. exact Bd.
Qed.

Lemma proof_of_count_patterns_entail_wit_4_7 : count_patterns_entail_wit_4_7.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_patterns_entail_wit_4_7_split_goal_1.
Qed.

Lemma proof_of_count_patterns_entail_wit_4_8_split_goal_1 : count_patterns_entail_wit_4_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply PlantRuns_write_zero_cell__runs_zero; [eassumption|lia|lia|lia| |].
  - apply PlantRight_zero__runs_zero. right; left; lia.
  - apply PlantDown_zero__runs_zero. right; right. rewrite (Plant_layout_read__runs_zero bytes (PlantGardenRows bytes n m) n m (i+1) j) by (assumption || lia). replace ((m+1)*(i+1)+j) with ((i+1)*(m+1)+j) by ring. assumption.
Qed.

Lemma proof_of_count_patterns_entail_wit_4_8 : count_patterns_entail_wit_4_8.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_patterns_entail_wit_4_8_split_goal_1.
Qed.

Lemma proof_of_count_patterns_entail_wit_4_9_split_goal_1 : count_patterns_entail_wit_4_9_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply PlantRuns_write_zero_cell__runs_zero; [eassumption|lia|lia|lia| |].
  - apply PlantRight_zero__runs_zero. right; right. rewrite (Plant_layout_read__runs_zero bytes (PlantGardenRows bytes n m) n m i (j+1)) by (assumption || lia). replace ((m+1)*i+(j+1)) with (i*(m+1)+(j+1)) by ring. assumption.
  - apply PlantDown_zero__runs_zero. right; right. rewrite (Plant_layout_read__runs_zero bytes (PlantGardenRows bytes n m) n m (i+1) j) by (assumption || lia). replace ((m+1)*(i+1)+j) with ((i+1)*(m+1)+j) by ring. assumption.
Qed.

Lemma proof_of_count_patterns_entail_wit_4_9 : count_patterns_entail_wit_4_9.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_patterns_entail_wit_4_9_split_goal_1.
Qed.

Lemma proof_of_count_patterns_entail_wit_4_10_split_goal_1 : count_patterns_entail_wit_4_10_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply PlantRuns_write_zero_cell__runs_zero; [eassumption|lia|lia|lia| |].
  - apply PlantRight_zero__runs_zero. left. rewrite (Plant_layout_read__runs_zero bytes (PlantGardenRows bytes n m) n m i j) by (assumption || lia). replace ((m+1)*i+j) with (i*(m+1)+j) by ring. assumption.
  - apply PlantDown_zero__runs_zero. left. rewrite (Plant_layout_read__runs_zero bytes (PlantGardenRows bytes n m) n m i j) by (assumption || lia). replace ((m+1)*i+j) with (i*(m+1)+j) by ring. assumption.
Qed.

Lemma proof_of_count_patterns_entail_wit_4_10 : count_patterns_entail_wit_4_10.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_patterns_entail_wit_4_10_split_goal_1.
Qed.

Lemma proof_of_count_patterns_entail_wit_5_split_goal_1 : count_patterns_entail_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply (proj1 (Plant_empty_sums__loop_handoffs _ _ _ 0)).
Qed.

Lemma proof_of_count_patterns_entail_wit_5_split_goal_2 : count_patterns_entail_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with H : PlantRuns _ _ _ _ _ ?i _ |- _ =>
    replace i with (-1) in H by lia; exact H end.
Qed.

Lemma proof_of_count_patterns_entail_wit_5 : count_patterns_entail_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_patterns_entail_wit_5_split_goal_1.
  - Goal_apply proof_of_count_patterns_entail_wit_5_split_goal_2.
Qed.

Lemma proof_of_count_patterns_entail_wit_6_split_goal_1 : count_patterns_entail_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_count_patterns_entail_wit_6_split_goal_2 : count_patterns_entail_wit_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intros; nia.
Qed.

Lemma proof_of_count_patterns_entail_wit_6 : count_patterns_entail_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_patterns_entail_wit_6_split_goal_1.
  - Goal_apply proof_of_count_patterns_entail_wit_6_split_goal_2.
Qed.

Lemma proof_of_count_patterns_entail_wit_7_1_split_goal_1 : count_patterns_entail_wit_7_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (Plant_counts_nonneg__geometry_counts (PlantGardenRows bytes n m) n m i j) as [HRnon [HDnon [HUnon _]]].
  pose proof (Plant_counts_nonneg__geometry_counts (PlantGardenRows bytes n m) n m (i-2) j) as [HRtwon _].
  destruct (PlantRuns_read__geometry_counts _ _ _ _ _ i j Defaults.inhabitant PreH29 ltac:(lia) ltac:(lia)) as [HreadR HreadD].
  destruct (PlantRuns_read__geometry_counts _ _ _ _ _ (i-2) j Defaults.inhabitant PreH29 ltac:(lia) ltac:(lia)) as [HreadRtwo HreadDtwo].
  pose proof (Plant_counts_nonneg__geometry_counts (PlantGardenRows bytes n m) n m (i-1) j) as [_ [_ [HUold _]]].
  assert (Hretval : 0 <= retval) by (rewrite PreH3, HreadRtwo; exact HRtwon).
  assert (Hretval2 : 0 <= retval_2) by (rewrite PreH2, HreadR; exact HRnon).
  assert (Hretval3 : 0 <= retval_3) by (rewrite PreH1, HreadD; exact HDnon).
  repeat rewrite Z.rem_mod_nonneg in * by
    (let rec nn := first [lia | apply Z.add_nonneg_nonneg; nn | apply Z.mul_nonneg_nonneg; nn |
      match goal with |- 0 <= Z.modulo ?a ?b => exact (proj1 (Z.mod_pos_bound a b ltac:(lia))) end |
      apply Z.rem_nonneg; nn] in nn).
  assert (Hcur : Znth j (Znth i (PlantGardenRows bytes n m) (@nil Z)) 0 = 48).
  { pose proof (PreH27 i j ltac:(lia) ltac:(lia)) as Hcell.
    rewrite (Plant_layout_default_read__geometry_counts bytes _ n m i j (@nil Z) PreH28 ltac:(lia) ltac:(lia)) in Hcell |- *.
    replace ((m+1)*i+j) with (i*(m+1)+j) in * by ring. lia. }
  assert (Hprev : Znth j (Znth (i-1) (PlantGardenRows bytes n m) (@nil Z)) 0 = 48).
  { rewrite (Plant_layout_default_read__geometry_counts bytes _ n m (i-1) j (@nil Z) PreH28 ltac:(lia) ltac:(lia)).
    replace ((m+1)*(i-1)+j) with ((i-1)*(m+1)+j) by ring. exact PreH4. }
  destruct (PlantRuns_read__geometry_counts _ _ _ _ _ (i-2) j Defaults.inhabitant PreH29 ltac:(lia) ltac:(lia)) as [Hr2 Hd2].
  destruct (PlantRuns_read__geometry_counts _ _ _ _ _ i j Defaults.inhabitant PreH29 ltac:(lia) ltac:(lia)) as [Hr Hd].
  eapply (Plant_prefix_mod_step__geometry_counts (PlantGardenRows bytes n m) n m i j total_c total_f ((upper+retval) mod 998244353) retval_2 retval_3); try eassumption; try lia.
  - rewrite (PlantUpper_step__geometry_counts (PlantGardenRows bytes n m) m i j ltac:(lia) Hcur Hprev).
    rewrite PreH26, PreH3, Hr2, Z.add_mod_idemp_l by lia. try rewrite Z.rem_mod_nonneg by lia. reflexivity.
Qed.

Lemma proof_of_count_patterns_entail_wit_7_1_split_goal_2 : count_patterns_entail_wit_7_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (Plant_counts_nonneg__geometry_counts (PlantGardenRows bytes n m) n m i j) as [HRnon [HDnon [HUnon _]]].
  pose proof (Plant_counts_nonneg__geometry_counts (PlantGardenRows bytes n m) n m (i-2) j) as [HRtwon _].
  destruct (PlantRuns_read__geometry_counts _ _ _ _ _ i j Defaults.inhabitant PreH29 ltac:(lia) ltac:(lia)) as [HreadR HreadD].
  destruct (PlantRuns_read__geometry_counts _ _ _ _ _ (i-2) j Defaults.inhabitant PreH29 ltac:(lia) ltac:(lia)) as [HreadRtwo HreadDtwo].
  pose proof (Plant_counts_nonneg__geometry_counts (PlantGardenRows bytes n m) n m (i-1) j) as [_ [_ [HUold _]]].
  assert (Hretval : 0 <= retval) by (rewrite PreH3, HreadRtwo; exact HRtwon).
  assert (Hretval2 : 0 <= retval_2) by (rewrite PreH2, HreadR; exact HRnon).
  assert (Hretval3 : 0 <= retval_3) by (rewrite PreH1, HreadD; exact HDnon).
  repeat rewrite Z.rem_mod_nonneg in * by
    (let rec nn := first [lia | apply Z.add_nonneg_nonneg; nn | apply Z.mul_nonneg_nonneg; nn |
      match goal with |- 0 <= Z.modulo ?a ?b => exact (proj1 (Z.mod_pos_bound a b ltac:(lia))) end |
      apply Z.rem_nonneg; nn] in nn).
  assert (Hcur : Znth j (Znth i (PlantGardenRows bytes n m) (@nil Z)) 0 = 48).
  { pose proof (PreH27 i j ltac:(lia) ltac:(lia)) as Hcell.
    rewrite (Plant_layout_default_read__geometry_counts bytes _ n m i j (@nil Z) PreH28 ltac:(lia) ltac:(lia)) in Hcell |- *.
    replace ((m+1)*i+j) with (i*(m+1)+j) in * by ring. lia. }
  assert (Hprev : Znth j (Znth (i-1) (PlantGardenRows bytes n m) (@nil Z)) 0 = 48).
  { rewrite (Plant_layout_default_read__geometry_counts bytes _ n m (i-1) j (@nil Z) PreH28 ltac:(lia) ltac:(lia)).
    replace ((m+1)*(i-1)+j) with ((i-1)*(m+1)+j) by ring. exact PreH4. }
  destruct (PlantRuns_read__geometry_counts _ _ _ _ _ (i-2) j Defaults.inhabitant PreH29 ltac:(lia) ltac:(lia)) as [Hr2 Hd2].
  replace (i+1-1) with i by lia.
  rewrite (PlantUpper_step__geometry_counts (PlantGardenRows bytes n m) m i j ltac:(lia) Hcur Hprev).
  rewrite PreH26, PreH3, Hr2, Z.add_mod_idemp_l by lia. try rewrite Z.rem_mod_nonneg by lia. reflexivity.
Qed.

Lemma proof_of_count_patterns_entail_wit_7_1_split_goal_3 : count_patterns_entail_wit_7_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (Plant_counts_nonneg__geometry_counts (PlantGardenRows bytes n m) n m i j) as [HRnon [HDnon [HUnon _]]].
  pose proof (Plant_counts_nonneg__geometry_counts (PlantGardenRows bytes n m) n m (i-2) j) as [HRtwon _].
  destruct (PlantRuns_read__geometry_counts _ _ _ _ _ i j Defaults.inhabitant PreH29 ltac:(lia) ltac:(lia)) as [HreadR HreadD].
  destruct (PlantRuns_read__geometry_counts _ _ _ _ _ (i-2) j Defaults.inhabitant PreH29 ltac:(lia) ltac:(lia)) as [HreadRtwo HreadDtwo].
  pose proof (Plant_counts_nonneg__geometry_counts (PlantGardenRows bytes n m) n m (i-1) j) as [_ [_ [HUold _]]].
  assert (Hretval : 0 <= retval) by (rewrite PreH3, HreadRtwo; exact HRtwon).
  assert (Hretval2 : 0 <= retval_2) by (rewrite PreH2, HreadR; exact HRnon).
  assert (Hretval3 : 0 <= retval_3) by (rewrite PreH1, HreadD; exact HDnon).
  repeat rewrite Z.rem_mod_nonneg in * by
    (let rec nn := first [lia | apply Z.add_nonneg_nonneg; nn | apply Z.mul_nonneg_nonneg; nn |
      match goal with |- 0 <= Z.modulo ?a ?b => exact (proj1 (Z.mod_pos_bound a b ltac:(lia))) end |
      apply Z.rem_nonneg; nn] in nn).
  match goal with |- ?a mod 998244353 < _ => exact (proj2 (Z.mod_pos_bound a 998244353 ltac:(lia)))
  | |- 0 <= ?a mod 998244353 => exact (proj1 (Z.mod_pos_bound a 998244353 ltac:(lia))) end.
Qed.

Lemma proof_of_count_patterns_entail_wit_7_1_split_goal_4 : count_patterns_entail_wit_7_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (Plant_counts_nonneg__geometry_counts (PlantGardenRows bytes n m) n m i j) as [HRnon [HDnon [HUnon _]]].
  pose proof (Plant_counts_nonneg__geometry_counts (PlantGardenRows bytes n m) n m (i-2) j) as [HRtwon _].
  destruct (PlantRuns_read__geometry_counts _ _ _ _ _ i j Defaults.inhabitant PreH29 ltac:(lia) ltac:(lia)) as [HreadR HreadD].
  destruct (PlantRuns_read__geometry_counts _ _ _ _ _ (i-2) j Defaults.inhabitant PreH29 ltac:(lia) ltac:(lia)) as [HreadRtwo HreadDtwo].
  pose proof (Plant_counts_nonneg__geometry_counts (PlantGardenRows bytes n m) n m (i-1) j) as [_ [_ [HUold _]]].
  assert (Hretval : 0 <= retval) by (rewrite PreH3, HreadRtwo; exact HRtwon).
  assert (Hretval2 : 0 <= retval_2) by (rewrite PreH2, HreadR; exact HRnon).
  assert (Hretval3 : 0 <= retval_3) by (rewrite PreH1, HreadD; exact HDnon).
  repeat rewrite Z.rem_mod_nonneg in * by
    (let rec nn := first [lia | apply Z.add_nonneg_nonneg; nn | apply Z.mul_nonneg_nonneg; nn |
      match goal with |- 0 <= Z.modulo ?a ?b => exact (proj1 (Z.mod_pos_bound a b ltac:(lia))) end |
      apply Z.rem_nonneg; nn] in nn).
  match goal with |- ?a mod 998244353 < _ => exact (proj2 (Z.mod_pos_bound a 998244353 ltac:(lia)))
  | |- 0 <= ?a mod 998244353 => exact (proj1 (Z.mod_pos_bound a 998244353 ltac:(lia))) end.
Qed.

Lemma proof_of_count_patterns_entail_wit_7_1_split_goal_5 : count_patterns_entail_wit_7_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (Plant_counts_nonneg__geometry_counts (PlantGardenRows bytes n m) n m i j) as [HRnon [HDnon [HUnon _]]].
  pose proof (Plant_counts_nonneg__geometry_counts (PlantGardenRows bytes n m) n m (i-2) j) as [HRtwon _].
  destruct (PlantRuns_read__geometry_counts _ _ _ _ _ i j Defaults.inhabitant PreH29 ltac:(lia) ltac:(lia)) as [HreadR HreadD].
  destruct (PlantRuns_read__geometry_counts _ _ _ _ _ (i-2) j Defaults.inhabitant PreH29 ltac:(lia) ltac:(lia)) as [HreadRtwo HreadDtwo].
  pose proof (Plant_counts_nonneg__geometry_counts (PlantGardenRows bytes n m) n m (i-1) j) as [_ [_ [HUold _]]].
  assert (Hretval : 0 <= retval) by (rewrite PreH3, HreadRtwo; exact HRtwon).
  assert (Hretval2 : 0 <= retval_2) by (rewrite PreH2, HreadR; exact HRnon).
  assert (Hretval3 : 0 <= retval_3) by (rewrite PreH1, HreadD; exact HDnon).
  repeat rewrite Z.rem_mod_nonneg in * by
    (let rec nn := first [lia | apply Z.add_nonneg_nonneg; nn | apply Z.mul_nonneg_nonneg; nn |
      match goal with |- 0 <= Z.modulo ?a ?b => exact (proj1 (Z.mod_pos_bound a b ltac:(lia))) end |
      apply Z.rem_nonneg; nn] in nn).
  match goal with |- ?a mod 998244353 < _ => exact (proj2 (Z.mod_pos_bound a 998244353 ltac:(lia)))
  | |- 0 <= ?a mod 998244353 => exact (proj1 (Z.mod_pos_bound a 998244353 ltac:(lia))) end.
Qed.

Lemma proof_of_count_patterns_entail_wit_7_1_split_goal_6 : count_patterns_entail_wit_7_1_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (Plant_counts_nonneg__geometry_counts (PlantGardenRows bytes n m) n m i j) as [HRnon [HDnon [HUnon _]]].
  pose proof (Plant_counts_nonneg__geometry_counts (PlantGardenRows bytes n m) n m (i-2) j) as [HRtwon _].
  destruct (PlantRuns_read__geometry_counts _ _ _ _ _ i j Defaults.inhabitant PreH29 ltac:(lia) ltac:(lia)) as [HreadR HreadD].
  destruct (PlantRuns_read__geometry_counts _ _ _ _ _ (i-2) j Defaults.inhabitant PreH29 ltac:(lia) ltac:(lia)) as [HreadRtwo HreadDtwo].
  pose proof (Plant_counts_nonneg__geometry_counts (PlantGardenRows bytes n m) n m (i-1) j) as [_ [_ [HUold _]]].
  assert (Hretval : 0 <= retval) by (rewrite PreH3, HreadRtwo; exact HRtwon).
  assert (Hretval2 : 0 <= retval_2) by (rewrite PreH2, HreadR; exact HRnon).
  assert (Hretval3 : 0 <= retval_3) by (rewrite PreH1, HreadD; exact HDnon).
  repeat rewrite Z.rem_mod_nonneg in * by
    (let rec nn := first [lia | apply Z.add_nonneg_nonneg; nn | apply Z.mul_nonneg_nonneg; nn |
      match goal with |- 0 <= Z.modulo ?a ?b => exact (proj1 (Z.mod_pos_bound a b ltac:(lia))) end |
      apply Z.rem_nonneg; nn] in nn).
  match goal with |- ?a mod 998244353 < _ => exact (proj2 (Z.mod_pos_bound a 998244353 ltac:(lia)))
  | |- 0 <= ?a mod 998244353 => exact (proj1 (Z.mod_pos_bound a 998244353 ltac:(lia))) end.
Qed.

Lemma proof_of_count_patterns_entail_wit_7_1_split_goal_7 : count_patterns_entail_wit_7_1_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (Plant_counts_nonneg__geometry_counts (PlantGardenRows bytes n m) n m i j) as [HRnon [HDnon [HUnon _]]].
  pose proof (Plant_counts_nonneg__geometry_counts (PlantGardenRows bytes n m) n m (i-2) j) as [HRtwon _].
  destruct (PlantRuns_read__geometry_counts _ _ _ _ _ i j Defaults.inhabitant PreH29 ltac:(lia) ltac:(lia)) as [HreadR HreadD].
  destruct (PlantRuns_read__geometry_counts _ _ _ _ _ (i-2) j Defaults.inhabitant PreH29 ltac:(lia) ltac:(lia)) as [HreadRtwo HreadDtwo].
  pose proof (Plant_counts_nonneg__geometry_counts (PlantGardenRows bytes n m) n m (i-1) j) as [_ [_ [HUold _]]].
  assert (Hretval : 0 <= retval) by (rewrite PreH3, HreadRtwo; exact HRtwon).
  assert (Hretval2 : 0 <= retval_2) by (rewrite PreH2, HreadR; exact HRnon).
  assert (Hretval3 : 0 <= retval_3) by (rewrite PreH1, HreadD; exact HDnon).
  repeat rewrite Z.rem_mod_nonneg in * by
    (let rec nn := first [lia | apply Z.add_nonneg_nonneg; nn | apply Z.mul_nonneg_nonneg; nn |
      match goal with |- 0 <= Z.modulo ?a ?b => exact (proj1 (Z.mod_pos_bound a b ltac:(lia))) end |
      apply Z.rem_nonneg; nn] in nn).
  match goal with |- ?a mod 998244353 < _ => exact (proj2 (Z.mod_pos_bound a 998244353 ltac:(lia)))
  | |- 0 <= ?a mod 998244353 => exact (proj1 (Z.mod_pos_bound a 998244353 ltac:(lia))) end.
Qed.

Lemma proof_of_count_patterns_entail_wit_7_1_split_goal_8 : count_patterns_entail_wit_7_1_split_goal_8.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (Plant_counts_nonneg__geometry_counts (PlantGardenRows bytes n m) n m i j) as [HRnon [HDnon [HUnon _]]].
  pose proof (Plant_counts_nonneg__geometry_counts (PlantGardenRows bytes n m) n m (i-2) j) as [HRtwon _].
  destruct (PlantRuns_read__geometry_counts _ _ _ _ _ i j Defaults.inhabitant PreH29 ltac:(lia) ltac:(lia)) as [HreadR HreadD].
  destruct (PlantRuns_read__geometry_counts _ _ _ _ _ (i-2) j Defaults.inhabitant PreH29 ltac:(lia) ltac:(lia)) as [HreadRtwo HreadDtwo].
  pose proof (Plant_counts_nonneg__geometry_counts (PlantGardenRows bytes n m) n m (i-1) j) as [_ [_ [HUold _]]].
  assert (Hretval : 0 <= retval) by (rewrite PreH3, HreadRtwo; exact HRtwon).
  assert (Hretval2 : 0 <= retval_2) by (rewrite PreH2, HreadR; exact HRnon).
  assert (Hretval3 : 0 <= retval_3) by (rewrite PreH1, HreadD; exact HDnon).
  repeat rewrite Z.rem_mod_nonneg in * by
    (let rec nn := first [lia | apply Z.add_nonneg_nonneg; nn | apply Z.mul_nonneg_nonneg; nn |
      match goal with |- 0 <= Z.modulo ?a ?b => exact (proj1 (Z.mod_pos_bound a b ltac:(lia))) end |
      apply Z.rem_nonneg; nn] in nn).
  match goal with |- ?a mod 998244353 < _ => exact (proj2 (Z.mod_pos_bound a 998244353 ltac:(lia)))
  | |- 0 <= ?a mod 998244353 => exact (proj1 (Z.mod_pos_bound a 998244353 ltac:(lia))) end.
Qed.

Lemma proof_of_count_patterns_entail_wit_7_1_split_goal_9 : count_patterns_entail_wit_7_1_split_goal_9.
Proof.
  LLM_pre_process ltac:(nia).
  all: nia.
Qed.

Lemma proof_of_count_patterns_entail_wit_7_1_split_goal_10 : count_patterns_entail_wit_7_1_split_goal_10.
Proof.
  LLM_pre_process ltac:(nia).
  all: nia.
Qed.

Lemma proof_of_count_patterns_entail_wit_7_1_split_goal_11 : count_patterns_entail_wit_7_1_split_goal_11.
Proof.
  LLM_pre_process ltac:(nia).
  all: nia.
Qed.

Lemma proof_of_count_patterns_entail_wit_7_1 : count_patterns_entail_wit_7_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_patterns_entail_wit_7_1_split_goal_1.
  - Goal_apply proof_of_count_patterns_entail_wit_7_1_split_goal_2.
  - Goal_apply proof_of_count_patterns_entail_wit_7_1_split_goal_3.
  - Goal_apply proof_of_count_patterns_entail_wit_7_1_split_goal_4.
  - Goal_apply proof_of_count_patterns_entail_wit_7_1_split_goal_5.
  - Goal_apply proof_of_count_patterns_entail_wit_7_1_split_goal_6.
  - Goal_apply proof_of_count_patterns_entail_wit_7_1_split_goal_7.
  - Goal_apply proof_of_count_patterns_entail_wit_7_1_split_goal_8.
  - Goal_apply proof_of_count_patterns_entail_wit_7_1_split_goal_9.
  - Goal_apply proof_of_count_patterns_entail_wit_7_1_split_goal_10.
  - Goal_apply proof_of_count_patterns_entail_wit_7_1_split_goal_11.
Qed.

Lemma proof_of_count_patterns_entail_wit_7_2_split_goal_1 : count_patterns_entail_wit_7_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  subst retval retval_2.
  pose proof (Plant_counts_nonneg__geometry_counts (PlantGardenRows bytes n m) n m i j) as [HRnon [HDnon [HUnon [HCnon HFnon]]]].
  pose proof (Plant_counts_nonneg__geometry_counts (PlantGardenRows bytes n m) n m (i-1) j) as [HRold [HDold [HUold _]]].
  destruct (PlantRuns_read__geometry_counts _ _ _ _ _ i j Defaults.inhabitant PreH27 ltac:(lia) ltac:(lia)) as [HreadR HreadD].
  assert (HRraw : 0 <= Znth j (Znth i r Defaults.inhabitant) 0) by (rewrite HreadR; exact HRnon).
  assert (HDraw : 0 <= Znth j (Znth i d Defaults.inhabitant) 0) by (rewrite HreadD; exact HDnon).
  try replace (i+1-1) with i by lia.
  repeat rewrite Z.rem_mod_nonneg in * by
    (let rec nn := first [lia | apply Z.add_nonneg_nonneg; nn | apply Z.mul_nonneg_nonneg; nn |
      match goal with |- 0 <= Z.modulo ?a ?b => exact (proj1 (Z.mod_pos_bound a b ltac:(lia))) end |
      apply Z.rem_nonneg; nn] in nn).
  assert (Hsmall : upper = 0).
  { rewrite PlantUpper_small__geometry_counts in PreH24 by lia. exact PreH24. }
  assert (Hu : upper = PlantUpper (PlantGardenRows bytes n m) m i j mod 998244353).
  { rewrite PlantUpper_small__geometry_counts by lia. exact Hsmall. }
  destruct (PlantRuns_read__geometry_counts _ _ _ _ _ i j Defaults.inhabitant PreH27 ltac:(lia) ltac:(lia)) as [Hr Hd].
  eapply Plant_prefix_mod_step__geometry_counts; eauto; lia.
Qed.

Lemma proof_of_count_patterns_entail_wit_7_2_split_goal_2 : count_patterns_entail_wit_7_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  subst retval retval_2.
  pose proof (Plant_counts_nonneg__geometry_counts (PlantGardenRows bytes n m) n m i j) as [HRnon [HDnon [HUnon [HCnon HFnon]]]].
  pose proof (Plant_counts_nonneg__geometry_counts (PlantGardenRows bytes n m) n m (i-1) j) as [HRold [HDold [HUold _]]].
  destruct (PlantRuns_read__geometry_counts _ _ _ _ _ i j Defaults.inhabitant PreH27 ltac:(lia) ltac:(lia)) as [HreadR HreadD].
  assert (HRraw : 0 <= Znth j (Znth i r Defaults.inhabitant) 0) by (rewrite HreadR; exact HRnon).
  assert (HDraw : 0 <= Znth j (Znth i d Defaults.inhabitant) 0) by (rewrite HreadD; exact HDnon).
  try replace (i+1-1) with i by lia.
  repeat rewrite Z.rem_mod_nonneg in * by
    (let rec nn := first [lia | apply Z.add_nonneg_nonneg; nn | apply Z.mul_nonneg_nonneg; nn |
      match goal with |- 0 <= Z.modulo ?a ?b => exact (proj1 (Z.mod_pos_bound a b ltac:(lia))) end |
      apply Z.rem_nonneg; nn] in nn).
  replace (i+1-1) with i by lia.
  rewrite PlantUpper_small__geometry_counts by lia.
  rewrite PlantUpper_small__geometry_counts in PreH24 by lia.
  exact PreH24.
Qed.

Lemma proof_of_count_patterns_entail_wit_7_2_split_goal_3 : count_patterns_entail_wit_7_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  subst retval retval_2.
  pose proof (Plant_counts_nonneg__geometry_counts (PlantGardenRows bytes n m) n m i j) as [HRnon [HDnon [HUnon [HCnon HFnon]]]].
  pose proof (Plant_counts_nonneg__geometry_counts (PlantGardenRows bytes n m) n m (i-1) j) as [HRold [HDold [HUold _]]].
  destruct (PlantRuns_read__geometry_counts _ _ _ _ _ i j Defaults.inhabitant PreH27 ltac:(lia) ltac:(lia)) as [HreadR HreadD].
  assert (HRraw : 0 <= Znth j (Znth i r Defaults.inhabitant) 0) by (rewrite HreadR; exact HRnon).
  assert (HDraw : 0 <= Znth j (Znth i d Defaults.inhabitant) 0) by (rewrite HreadD; exact HDnon).
  try replace (i+1-1) with i by lia.
  repeat rewrite Z.rem_mod_nonneg in * by
    (let rec nn := first [lia | apply Z.add_nonneg_nonneg; nn | apply Z.mul_nonneg_nonneg; nn |
      match goal with |- 0 <= Z.modulo ?a ?b => exact (proj1 (Z.mod_pos_bound a b ltac:(lia))) end |
      apply Z.rem_nonneg; nn] in nn).
  match goal with |- context [?a mod 998244353] => pose proof (Z.mod_pos_bound a 998244353 ltac:(lia)) end.
  lia.
Qed.

Lemma proof_of_count_patterns_entail_wit_7_2_split_goal_4 : count_patterns_entail_wit_7_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia).
  subst retval retval_2.
  pose proof (Plant_counts_nonneg__geometry_counts (PlantGardenRows bytes n m) n m i j) as [HRnon [HDnon [HUnon [HCnon HFnon]]]].
  pose proof (Plant_counts_nonneg__geometry_counts (PlantGardenRows bytes n m) n m (i-1) j) as [HRold [HDold [HUold _]]].
  destruct (PlantRuns_read__geometry_counts _ _ _ _ _ i j Defaults.inhabitant PreH27 ltac:(lia) ltac:(lia)) as [HreadR HreadD].
  assert (HRraw : 0 <= Znth j (Znth i r Defaults.inhabitant) 0) by (rewrite HreadR; exact HRnon).
  assert (HDraw : 0 <= Znth j (Znth i d Defaults.inhabitant) 0) by (rewrite HreadD; exact HDnon).
  try replace (i+1-1) with i by lia.
  repeat rewrite Z.rem_mod_nonneg in * by
    (let rec nn := first [lia | apply Z.add_nonneg_nonneg; nn | apply Z.mul_nonneg_nonneg; nn |
      match goal with |- 0 <= Z.modulo ?a ?b => exact (proj1 (Z.mod_pos_bound a b ltac:(lia))) end |
      apply Z.rem_nonneg; nn] in nn).
  match goal with |- context [?a mod 998244353] => pose proof (Z.mod_pos_bound a 998244353 ltac:(lia)) end.
  lia.
Qed.

Lemma proof_of_count_patterns_entail_wit_7_2_split_goal_5 : count_patterns_entail_wit_7_2_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia).
  subst retval retval_2.
  pose proof (Plant_counts_nonneg__geometry_counts (PlantGardenRows bytes n m) n m i j) as [HRnon [HDnon [HUnon [HCnon HFnon]]]].
  pose proof (Plant_counts_nonneg__geometry_counts (PlantGardenRows bytes n m) n m (i-1) j) as [HRold [HDold [HUold _]]].
  destruct (PlantRuns_read__geometry_counts _ _ _ _ _ i j Defaults.inhabitant PreH27 ltac:(lia) ltac:(lia)) as [HreadR HreadD].
  assert (HRraw : 0 <= Znth j (Znth i r Defaults.inhabitant) 0) by (rewrite HreadR; exact HRnon).
  assert (HDraw : 0 <= Znth j (Znth i d Defaults.inhabitant) 0) by (rewrite HreadD; exact HDnon).
  try replace (i+1-1) with i by lia.
  repeat rewrite Z.rem_mod_nonneg in * by
    (let rec nn := first [lia | apply Z.add_nonneg_nonneg; nn | apply Z.mul_nonneg_nonneg; nn |
      match goal with |- 0 <= Z.modulo ?a ?b => exact (proj1 (Z.mod_pos_bound a b ltac:(lia))) end |
      apply Z.rem_nonneg; nn] in nn).
  match goal with |- context [?a mod 998244353] => pose proof (Z.mod_pos_bound a 998244353 ltac:(lia)) end.
  lia.
Qed.

Lemma proof_of_count_patterns_entail_wit_7_2_split_goal_6 : count_patterns_entail_wit_7_2_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia).
  subst retval retval_2.
  pose proof (Plant_counts_nonneg__geometry_counts (PlantGardenRows bytes n m) n m i j) as [HRnon [HDnon [HUnon [HCnon HFnon]]]].
  pose proof (Plant_counts_nonneg__geometry_counts (PlantGardenRows bytes n m) n m (i-1) j) as [HRold [HDold [HUold _]]].
  destruct (PlantRuns_read__geometry_counts _ _ _ _ _ i j Defaults.inhabitant PreH27 ltac:(lia) ltac:(lia)) as [HreadR HreadD].
  assert (HRraw : 0 <= Znth j (Znth i r Defaults.inhabitant) 0) by (rewrite HreadR; exact HRnon).
  assert (HDraw : 0 <= Znth j (Znth i d Defaults.inhabitant) 0) by (rewrite HreadD; exact HDnon).
  try replace (i+1-1) with i by lia.
  repeat rewrite Z.rem_mod_nonneg in * by
    (let rec nn := first [lia | apply Z.add_nonneg_nonneg; nn | apply Z.mul_nonneg_nonneg; nn |
      match goal with |- 0 <= Z.modulo ?a ?b => exact (proj1 (Z.mod_pos_bound a b ltac:(lia))) end |
      apply Z.rem_nonneg; nn] in nn).
  match goal with |- context [?a mod 998244353] => pose proof (Z.mod_pos_bound a 998244353 ltac:(lia)) end.
  lia.
Qed.

Lemma proof_of_count_patterns_entail_wit_7_2_split_goal_7 : count_patterns_entail_wit_7_2_split_goal_7.
Proof.
  LLM_pre_process ltac:(nia).
Qed.

Lemma proof_of_count_patterns_entail_wit_7_2_split_goal_8 : count_patterns_entail_wit_7_2_split_goal_8.
Proof.
  LLM_pre_process ltac:(nia).
Qed.

Lemma proof_of_count_patterns_entail_wit_7_2_split_goal_9 : count_patterns_entail_wit_7_2_split_goal_9.
Proof.
  LLM_pre_process ltac:(nia).
Qed.

Lemma proof_of_count_patterns_entail_wit_7_2 : count_patterns_entail_wit_7_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_patterns_entail_wit_7_2_split_goal_1.
  - Goal_apply proof_of_count_patterns_entail_wit_7_2_split_goal_2.
  - Goal_apply proof_of_count_patterns_entail_wit_7_2_split_goal_3.
  - Goal_apply proof_of_count_patterns_entail_wit_7_2_split_goal_4.
  - Goal_apply proof_of_count_patterns_entail_wit_7_2_split_goal_5.
  - Goal_apply proof_of_count_patterns_entail_wit_7_2_split_goal_6.
  - Goal_apply proof_of_count_patterns_entail_wit_7_2_split_goal_7.
  - Goal_apply proof_of_count_patterns_entail_wit_7_2_split_goal_8.
  - Goal_apply proof_of_count_patterns_entail_wit_7_2_split_goal_9.
Qed.

Lemma proof_of_count_patterns_entail_wit_7_3_split_goal_1 : count_patterns_entail_wit_7_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  subst retval retval_2.
  pose proof (Plant_counts_nonneg__geometry_counts (PlantGardenRows bytes n m) n m i j) as [HRnon [HDnon [HUnon [HCnon HFnon]]]].
  pose proof (Plant_counts_nonneg__geometry_counts (PlantGardenRows bytes n m) n m (i-1) j) as [HRold [HDold [HUold _]]].
  destruct (PlantRuns_read__geometry_counts _ _ _ _ _ i j Defaults.inhabitant PreH28 ltac:(lia) ltac:(lia)) as [HreadR HreadD].
  assert (HRraw : 0 <= Znth j (Znth i r Defaults.inhabitant) 0) by (rewrite HreadR; exact HRnon).
  assert (HDraw : 0 <= Znth j (Znth i d Defaults.inhabitant) 0) by (rewrite HreadD; exact HDnon).
  try replace (i+1-1) with i by lia.
  repeat rewrite Z.rem_mod_nonneg in * by
    (let rec nn := first [lia | apply Z.add_nonneg_nonneg; nn | apply Z.mul_nonneg_nonneg; nn |
      match goal with |- 0 <= Z.modulo ?a ?b => exact (proj1 (Z.mod_pos_bound a b ltac:(lia))) end |
      apply Z.rem_nonneg; nn] in nn).
  assert (Hblock : Znth j (Znth (i-1) (PlantGardenRows bytes n m) (@nil Z)) 0 <> 48).
  { rewrite (Plant_layout_default_read__geometry_counts bytes _ n m (i-1) j (@nil Z) PreH27 ltac:(lia) ltac:(lia)).
    replace ((m+1)*(i-1)+j) with ((i-1)*(m+1)+j) by ring. exact PreH3. }
  assert (Hold : PlantUpper (PlantGardenRows bytes n m) m (i-1) j = 0).
  { eapply (PlantUpper_blocked__geometry_counts _ _ _ _ (i-1)); [lia|intros; lia|exact Hblock]. }
  assert (Hnew : PlantUpper (PlantGardenRows bytes n m) m i j = 0).
  { eapply (PlantUpper_blocked__geometry_counts _ _ _ _ (i-1)); [lia|intros; lia|exact Hblock]. }
  assert (Hu : upper = PlantUpper (PlantGardenRows bytes n m) m i j mod 998244353).
  { rewrite Hnew. rewrite Hold in PreH25. exact PreH25. }  destruct (PlantRuns_read__geometry_counts _ _ _ _ _ i j Defaults.inhabitant PreH28 ltac:(lia) ltac:(lia)) as [Hr Hd].
  eapply Plant_prefix_mod_step__geometry_counts; eauto; lia.
Qed.

Lemma proof_of_count_patterns_entail_wit_7_3_split_goal_2 : count_patterns_entail_wit_7_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  subst retval retval_2.
  pose proof (Plant_counts_nonneg__geometry_counts (PlantGardenRows bytes n m) n m i j) as [HRnon [HDnon [HUnon [HCnon HFnon]]]].
  pose proof (Plant_counts_nonneg__geometry_counts (PlantGardenRows bytes n m) n m (i-1) j) as [HRold [HDold [HUold _]]].
  destruct (PlantRuns_read__geometry_counts _ _ _ _ _ i j Defaults.inhabitant PreH28 ltac:(lia) ltac:(lia)) as [HreadR HreadD].
  assert (HRraw : 0 <= Znth j (Znth i r Defaults.inhabitant) 0) by (rewrite HreadR; exact HRnon).
  assert (HDraw : 0 <= Znth j (Znth i d Defaults.inhabitant) 0) by (rewrite HreadD; exact HDnon).
  try replace (i+1-1) with i by lia.
  repeat rewrite Z.rem_mod_nonneg in * by
    (let rec nn := first [lia | apply Z.add_nonneg_nonneg; nn | apply Z.mul_nonneg_nonneg; nn |
      match goal with |- 0 <= Z.modulo ?a ?b => exact (proj1 (Z.mod_pos_bound a b ltac:(lia))) end |
      apply Z.rem_nonneg; nn] in nn).
  assert (Hblock : Znth j (Znth (i-1) (PlantGardenRows bytes n m) (@nil Z)) 0 <> 48).
  { rewrite (Plant_layout_default_read__geometry_counts bytes _ n m (i-1) j (@nil Z) PreH27 ltac:(lia) ltac:(lia)).
    replace ((m+1)*(i-1)+j) with ((i-1)*(m+1)+j) by ring. exact PreH3. }
  assert (Hold : PlantUpper (PlantGardenRows bytes n m) m (i-1) j = 0).
  { eapply (PlantUpper_blocked__geometry_counts _ _ _ _ (i-1)); [lia|intros; lia|exact Hblock]. }
  assert (Hnew : PlantUpper (PlantGardenRows bytes n m) m i j = 0).
  { eapply (PlantUpper_blocked__geometry_counts _ _ _ _ (i-1)); [lia|intros; lia|exact Hblock]. }
  assert (Hu : upper = PlantUpper (PlantGardenRows bytes n m) m i j mod 998244353).
  { rewrite Hnew. rewrite Hold in PreH25. exact PreH25. }
  exact Hu.
Qed.

Lemma proof_of_count_patterns_entail_wit_7_3_split_goal_3 : count_patterns_entail_wit_7_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  subst retval retval_2.
  pose proof (Plant_counts_nonneg__geometry_counts (PlantGardenRows bytes n m) n m i j) as [HRnon [HDnon [HUnon [HCnon HFnon]]]].
  pose proof (Plant_counts_nonneg__geometry_counts (PlantGardenRows bytes n m) n m (i-1) j) as [HRold [HDold [HUold _]]].
  destruct (PlantRuns_read__geometry_counts _ _ _ _ _ i j Defaults.inhabitant PreH28 ltac:(lia) ltac:(lia)) as [HreadR HreadD].
  assert (HRraw : 0 <= Znth j (Znth i r Defaults.inhabitant) 0) by (rewrite HreadR; exact HRnon).
  assert (HDraw : 0 <= Znth j (Znth i d Defaults.inhabitant) 0) by (rewrite HreadD; exact HDnon).
  try replace (i+1-1) with i by lia.
  repeat rewrite Z.rem_mod_nonneg in * by
    (let rec nn := first [lia | apply Z.add_nonneg_nonneg; nn | apply Z.mul_nonneg_nonneg; nn |
      match goal with |- 0 <= Z.modulo ?a ?b => exact (proj1 (Z.mod_pos_bound a b ltac:(lia))) end |
      apply Z.rem_nonneg; nn] in nn).
  match goal with |- context [?a mod 998244353] => pose proof (Z.mod_pos_bound a 998244353 ltac:(lia)) end.
  lia.
Qed.

Lemma proof_of_count_patterns_entail_wit_7_3_split_goal_4 : count_patterns_entail_wit_7_3_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia).
  subst retval retval_2.
  pose proof (Plant_counts_nonneg__geometry_counts (PlantGardenRows bytes n m) n m i j) as [HRnon [HDnon [HUnon [HCnon HFnon]]]].
  pose proof (Plant_counts_nonneg__geometry_counts (PlantGardenRows bytes n m) n m (i-1) j) as [HRold [HDold [HUold _]]].
  destruct (PlantRuns_read__geometry_counts _ _ _ _ _ i j Defaults.inhabitant PreH28 ltac:(lia) ltac:(lia)) as [HreadR HreadD].
  assert (HRraw : 0 <= Znth j (Znth i r Defaults.inhabitant) 0) by (rewrite HreadR; exact HRnon).
  assert (HDraw : 0 <= Znth j (Znth i d Defaults.inhabitant) 0) by (rewrite HreadD; exact HDnon).
  try replace (i+1-1) with i by lia.
  repeat rewrite Z.rem_mod_nonneg in * by
    (let rec nn := first [lia | apply Z.add_nonneg_nonneg; nn | apply Z.mul_nonneg_nonneg; nn |
      match goal with |- 0 <= Z.modulo ?a ?b => exact (proj1 (Z.mod_pos_bound a b ltac:(lia))) end |
      apply Z.rem_nonneg; nn] in nn).
  match goal with |- context [?a mod 998244353] => pose proof (Z.mod_pos_bound a 998244353 ltac:(lia)) end.
  lia.
Qed.

Lemma proof_of_count_patterns_entail_wit_7_3_split_goal_5 : count_patterns_entail_wit_7_3_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia).
  subst retval retval_2.
  pose proof (Plant_counts_nonneg__geometry_counts (PlantGardenRows bytes n m) n m i j) as [HRnon [HDnon [HUnon [HCnon HFnon]]]].
  pose proof (Plant_counts_nonneg__geometry_counts (PlantGardenRows bytes n m) n m (i-1) j) as [HRold [HDold [HUold _]]].
  destruct (PlantRuns_read__geometry_counts _ _ _ _ _ i j Defaults.inhabitant PreH28 ltac:(lia) ltac:(lia)) as [HreadR HreadD].
  assert (HRraw : 0 <= Znth j (Znth i r Defaults.inhabitant) 0) by (rewrite HreadR; exact HRnon).
  assert (HDraw : 0 <= Znth j (Znth i d Defaults.inhabitant) 0) by (rewrite HreadD; exact HDnon).
  try replace (i+1-1) with i by lia.
  repeat rewrite Z.rem_mod_nonneg in * by
    (let rec nn := first [lia | apply Z.add_nonneg_nonneg; nn | apply Z.mul_nonneg_nonneg; nn |
      match goal with |- 0 <= Z.modulo ?a ?b => exact (proj1 (Z.mod_pos_bound a b ltac:(lia))) end |
      apply Z.rem_nonneg; nn] in nn).
  match goal with |- context [?a mod 998244353] => pose proof (Z.mod_pos_bound a 998244353 ltac:(lia)) end.
  lia.
Qed.

Lemma proof_of_count_patterns_entail_wit_7_3_split_goal_6 : count_patterns_entail_wit_7_3_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia).
  subst retval retval_2.
  pose proof (Plant_counts_nonneg__geometry_counts (PlantGardenRows bytes n m) n m i j) as [HRnon [HDnon [HUnon [HCnon HFnon]]]].
  pose proof (Plant_counts_nonneg__geometry_counts (PlantGardenRows bytes n m) n m (i-1) j) as [HRold [HDold [HUold _]]].
  destruct (PlantRuns_read__geometry_counts _ _ _ _ _ i j Defaults.inhabitant PreH28 ltac:(lia) ltac:(lia)) as [HreadR HreadD].
  assert (HRraw : 0 <= Znth j (Znth i r Defaults.inhabitant) 0) by (rewrite HreadR; exact HRnon).
  assert (HDraw : 0 <= Znth j (Znth i d Defaults.inhabitant) 0) by (rewrite HreadD; exact HDnon).
  try replace (i+1-1) with i by lia.
  repeat rewrite Z.rem_mod_nonneg in * by
    (let rec nn := first [lia | apply Z.add_nonneg_nonneg; nn | apply Z.mul_nonneg_nonneg; nn |
      match goal with |- 0 <= Z.modulo ?a ?b => exact (proj1 (Z.mod_pos_bound a b ltac:(lia))) end |
      apply Z.rem_nonneg; nn] in nn).
  match goal with |- context [?a mod 998244353] => pose proof (Z.mod_pos_bound a 998244353 ltac:(lia)) end.
  lia.
Qed.

Lemma proof_of_count_patterns_entail_wit_7_3_split_goal_7 : count_patterns_entail_wit_7_3_split_goal_7.
Proof.
  LLM_pre_process ltac:(nia).
Qed.

Lemma proof_of_count_patterns_entail_wit_7_3_split_goal_8 : count_patterns_entail_wit_7_3_split_goal_8.
Proof.
  LLM_pre_process ltac:(nia).
Qed.

Lemma proof_of_count_patterns_entail_wit_7_3_split_goal_9 : count_patterns_entail_wit_7_3_split_goal_9.
Proof.
  LLM_pre_process ltac:(nia).
Qed.

Lemma proof_of_count_patterns_entail_wit_7_3 : count_patterns_entail_wit_7_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_patterns_entail_wit_7_3_split_goal_1.
  - Goal_apply proof_of_count_patterns_entail_wit_7_3_split_goal_2.
  - Goal_apply proof_of_count_patterns_entail_wit_7_3_split_goal_3.
  - Goal_apply proof_of_count_patterns_entail_wit_7_3_split_goal_4.
  - Goal_apply proof_of_count_patterns_entail_wit_7_3_split_goal_5.
  - Goal_apply proof_of_count_patterns_entail_wit_7_3_split_goal_6.
  - Goal_apply proof_of_count_patterns_entail_wit_7_3_split_goal_7.
  - Goal_apply proof_of_count_patterns_entail_wit_7_3_split_goal_8.
  - Goal_apply proof_of_count_patterns_entail_wit_7_3_split_goal_9.
Qed.

Lemma proof_of_count_patterns_entail_wit_7_4_split_goal_1 : count_patterns_entail_wit_7_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hb : Znth j (Znth i (PlantGardenRows bytes n m) (@nil Z)) 0 <> 48).
  { rewrite (Plant_layout_default_read__geometry_counts bytes _ n m i j (@nil Z) PreH23 ltac:(lia) ltac:(lia)).
    replace ((m+1)*i+j) with (i*(m+1)+j) by ring. lia. }
  pose proof (PlantPrefix_row_step__geometry_counts _ _ _ _ _ _ _ PreH9 PreH25) as HS.
  rewrite PlantCAt_blocked__geometry_counts, PlantFAt_blocked__geometry_counts in HS by exact Hb.
  rewrite !Z.add_0_r, !Z.mod_small in HS by lia. exact HS.
Qed.

Lemma proof_of_count_patterns_entail_wit_7_4_split_goal_2 : count_patterns_entail_wit_7_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  replace (i+1-1) with i by lia.
  assert (Hb : Znth j (Znth i (PlantGardenRows bytes n m) (@nil Z)) 0 <> 48).
  { rewrite (Plant_layout_default_read__geometry_counts bytes _ n m i j (@nil Z) PreH23 ltac:(lia) ltac:(lia)).
    replace ((m+1)*i+j) with (i*(m+1)+j) by ring. lia. }
  rewrite (PlantUpper_blocked__geometry_counts _ _ _ _ i) by (intros; lia).
  reflexivity.
Qed.

Lemma proof_of_count_patterns_entail_wit_7_4_split_goal_3 : count_patterns_entail_wit_7_4_split_goal_3.
Proof.
  LLM_pre_process ltac:(nia).
Qed.

Lemma proof_of_count_patterns_entail_wit_7_4_split_goal_4 : count_patterns_entail_wit_7_4_split_goal_4.
Proof.
  LLM_pre_process ltac:(nia).
Qed.

Lemma proof_of_count_patterns_entail_wit_7_4_split_goal_5 : count_patterns_entail_wit_7_4_split_goal_5.
Proof.
  LLM_pre_process ltac:(nia).
Qed.

Lemma proof_of_count_patterns_entail_wit_7_4 : count_patterns_entail_wit_7_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_patterns_entail_wit_7_4_split_goal_1.
  - Goal_apply proof_of_count_patterns_entail_wit_7_4_split_goal_2.
  - Goal_apply proof_of_count_patterns_entail_wit_7_4_split_goal_3.
  - Goal_apply proof_of_count_patterns_entail_wit_7_4_split_goal_4.
  - Goal_apply proof_of_count_patterns_entail_wit_7_4_split_goal_5.
Qed.

Lemma proof_of_count_patterns_entail_wit_8_split_goal_1 : count_patterns_entail_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply PlantPrefix_column_step__loop_handoffs; [lia|].
  match goal with H : PlantPrefix _ _ _ _ ?i _ _ |- _ =>
    replace i with n in H by lia; exact H end.
Qed.

Lemma proof_of_count_patterns_entail_wit_8 : count_patterns_entail_wit_8.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_patterns_entail_wit_8_split_goal_1.
Qed.

Lemma proof_of_count_patterns_return_wit_1_split_goal_1 : count_patterns_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  assert (j = m) by lia. subst j.
  apply PlantPrefix_complete__shape_encoding; [lia | exact PreH15].
Qed.

Lemma proof_of_count_patterns_return_wit_1 : count_patterns_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_patterns_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_plant_solve_return_wit_1_split_goal_1 : plant_solve_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  unfold PlantSpec in PreH5 |- *.
  destruct PreH5 as (HE & HC & HF).
  rewrite Z.mul_1_l in HC, HF.
  rewrite HC, HF.
  split; [exact HE | split; reflexivity].
Qed.

Lemma proof_of_plant_solve_return_wit_1 : plant_solve_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_plant_solve_return_wit_1_split_goal_1.
Qed.
