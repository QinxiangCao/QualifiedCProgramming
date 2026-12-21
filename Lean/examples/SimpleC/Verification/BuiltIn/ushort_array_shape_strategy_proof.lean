import SimpleC.Verification.BuiltIn.ushort_array_shape_strategy_goal

set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

namespace SimpleC.Verification.BuiltIn.ushort_array_shape_strategy_proof

variable [programVariables : SimpleC.SL.CNotation.CEnv]

open AUXLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC

local instance ushort_array_shapeStrategyProofSacContext : SacContext := { CRules := naive_C_Rules }


private noncomputable abbrev proofRules : AggregateRules := naive_C_Rules

theorem ushort_array_shape_strategy1_correctness : SimpleC.Verification.BuiltIn.ushort_array_shape_strategy_goal.ushort_array_shape_strategy1 := by
  unfold SimpleC.Verification.BuiltIn.ushort_array_shape_strategy_goal.ushort_array_shape_strategy1
  pre_process_default
  simp only [sizeof_ushort]
  pureIntros
  subst_vars
  sep_apply (proofRules.UShortArray.full_shape_split_to_missing_i_shape p i n (by omega))
  Intros v0
  Exists v0
  all_goals (try cancel; try wand_elim; pureIntros; subst_vars; try cancel; try entailer!)
  all_goals (try exact fun _ h => h)
  Intros_r v
  wand_elim
  pureIntros
  entailer!

theorem ushort_array_shape_strategy3_correctness : SimpleC.Verification.BuiltIn.ushort_array_shape_strategy_goal.ushort_array_shape_strategy3 := by
  unfold SimpleC.Verification.BuiltIn.ushort_array_shape_strategy_goal.ushort_array_shape_strategy3
  pre_process_default
  simp only [sizeof_ushort]
  pureIntros
  subst_vars
  sep_apply (proofRules.UShortArray.seg_shape_split_to_missing_i_shape p x x y (by omega))
  Intros v0
  Exists v0
  sep_apply (proofRules.UShortArray.missing_i_shape_to_seg_shape_head p x y (by omega))
  all_goals (try cancel; try wand_elim; pureIntros; subst_vars; try cancel; try entailer!)
  all_goals (try exact fun _ h => h)
  Intros_r v
  wand_elim
  pureIntros
  entailer!

theorem ushort_array_shape_strategy6_correctness : SimpleC.Verification.BuiltIn.ushort_array_shape_strategy_goal.ushort_array_shape_strategy6 := by
  unfold SimpleC.Verification.BuiltIn.ushort_array_shape_strategy_goal.ushort_array_shape_strategy6
  pre_process_default
  pureIntros
  subst_vars
  exact fun s h => (proofRules.UShortArray.seg_shape_empty _ _).1 s h _
  all_goals (try cancel; try wand_elim; pureIntros; subst_vars; try cancel; try entailer!)
  all_goals (try exact fun _ h => h)

theorem ushort_array_shape_strategy7_correctness : SimpleC.Verification.BuiltIn.ushort_array_shape_strategy_goal.ushort_array_shape_strategy7 := by
  unfold SimpleC.Verification.BuiltIn.ushort_array_shape_strategy_goal.ushort_array_shape_strategy7
  pre_process_default
  pureIntros
  subst_vars
  exact (proofRules.UShortArray.seg_shape_empty _ _).2
  all_goals (try cancel; try wand_elim; pureIntros; subst_vars; try cancel; try entailer!)
  all_goals (try exact fun _ h => h)

theorem ushort_array_shape_strategy8_correctness : SimpleC.Verification.BuiltIn.ushort_array_shape_strategy_goal.ushort_array_shape_strategy8 := by
  unfold SimpleC.Verification.BuiltIn.ushort_array_shape_strategy_goal.ushort_array_shape_strategy8
  pre_process_default
  pureIntros
  subst_vars
  exact (proofRules.UShortArray.full_shape_empty _).2
  all_goals (try cancel; try wand_elim; pureIntros; subst_vars; try cancel; try entailer!)
  all_goals (try exact fun _ h => h)

theorem ushort_array_shape_strategy9_correctness : SimpleC.Verification.BuiltIn.ushort_array_shape_strategy_goal.ushort_array_shape_strategy9 := by
  unfold SimpleC.Verification.BuiltIn.ushort_array_shape_strategy_goal.ushort_array_shape_strategy9
  pre_process_default
  pureIntros
  subst_vars
  sep_apply (proofRules.UShortArray.seg_shape_to_full_shape p 0 n)
  simp only [Int.zero_mul, Int.add_zero, Int.sub_zero]
  all_goals (try cancel; try wand_elim; pureIntros; subst_vars; try cancel; try entailer!)
  all_goals (try exact fun _ h => h)

theorem ushort_array_shape_strategy10_correctness : SimpleC.Verification.BuiltIn.ushort_array_shape_strategy_goal.ushort_array_shape_strategy10 := by
  unfold SimpleC.Verification.BuiltIn.ushort_array_shape_strategy_goal.ushort_array_shape_strategy10
  pre_process_default
  all_goals (pureIntros; subst_vars; try cancel; try entailer!)








theorem ushort_array_shape_strategy2_correctness : SimpleC.Verification.BuiltIn.ushort_array_shape_strategy_goal.ushort_array_shape_strategy2 := by
  unfold SimpleC.Verification.BuiltIn.ushort_array_shape_strategy_goal.ushort_array_shape_strategy2
  pre_process_default
  simp only [sizeof_ushort]
  pureIntros
  subst_vars
  sep_apply (proofRules.UShortArray.missing_i_shape_merge_to_full_shape p i n v (by omega))
  all_goals (try cancel; try wand_elim; pureIntros; subst_vars; try cancel; try entailer!)
  all_goals (try exact fun _ h => h)

theorem ushort_array_shape_strategy4_correctness : SimpleC.Verification.BuiltIn.ushort_array_shape_strategy_goal.ushort_array_shape_strategy4 := by
  unfold SimpleC.Verification.BuiltIn.ushort_array_shape_strategy_goal.ushort_array_shape_strategy4
  pre_process_default
  simp only [sizeof_ushort]
  pureIntros
  subst_vars
  sep_apply (proofRules.UShortArray.seg_shape_single p i v)
  prop_apply (proofRules.UShortArray.seg_shape_valid p (i+1) y)
  pureIntros
  sep_apply (proofRules.UShortArray.seg_shape_merge_to_seg_shape p i (i+1) y (by omega))
  all_goals (try cancel; try wand_elim; pureIntros; subst_vars; try cancel; try entailer!)
  all_goals (try exact fun _ h => h)

theorem ushort_array_shape_strategy5_correctness : SimpleC.Verification.BuiltIn.ushort_array_shape_strategy_goal.ushort_array_shape_strategy5 := by
  unfold SimpleC.Verification.BuiltIn.ushort_array_shape_strategy_goal.ushort_array_shape_strategy5
  pre_process_default
  simp only [sizeof_ushort]
  pureIntros
  subst_vars
  sep_apply (proofRules.UShortArray.seg_shape_single p z v)
  prop_apply (proofRules.UShortArray.seg_shape_valid p y z)
  pureIntros
  sep_apply (proofRules.UShortArray.seg_shape_merge_to_seg_shape p y z (z+1) (by omega))
  all_goals (try cancel; try wand_elim; pureIntros; subst_vars; try cancel; try entailer!)
  all_goals (try exact fun _ h => h)




end SimpleC.Verification.BuiltIn.ushort_array_shape_strategy_proof
