import SimpleC.Verification.BuiltIn.undef_ushort_array_strategy_goal

set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

namespace SimpleC.Verification.BuiltIn.undef_ushort_array_strategy_proof

variable [programVariables : SimpleC.SL.CNotation.CEnv]

open AUXLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC

local instance undef_ushort_arrayStrategyProofSacContext : SacContext := { CRules := naive_C_Rules }

private noncomputable abbrev proofRules : AggregateRules := naive_C_Rules


theorem undef_ushort_array_strategy1_correctness : SimpleC.Verification.BuiltIn.undef_ushort_array_strategy_goal.undef_ushort_array_strategy1 := by
  unfold SimpleC.Verification.BuiltIn.undef_ushort_array_strategy_goal.undef_ushort_array_strategy1
  pre_process_default
  simp only [sizeof_ushort]
  pureIntros
  subst_vars
  sep_apply (proofRules.UShortArray.undef_full_split_to_undef_missing_i p i n (by omega))
  all_goals (try cancel; wand_elim; pureIntros; subst_vars; try cancel; try entailer!; try exact fun _ h => h)

  all_goals (try exact fun _ h => h)

theorem undef_ushort_array_strategy2_correctness : SimpleC.Verification.BuiltIn.undef_ushort_array_strategy_goal.undef_ushort_array_strategy2 := by
  unfold SimpleC.Verification.BuiltIn.undef_ushort_array_strategy_goal.undef_ushort_array_strategy2
  pre_process_default
  pureIntros
  subst_vars
  refine naive_C_Rules.toContext.derivable1_trans _ _ _ ?_ (proofRules.UShortArray.undef_missing_i_merge_to_undef_full p i n (by omega))
  entailer!
  all_goals (try assumption; try exact fun _ h => h)

theorem undef_ushort_array_strategy3_correctness : SimpleC.Verification.BuiltIn.undef_ushort_array_strategy_goal.undef_ushort_array_strategy3 := by
  unfold SimpleC.Verification.BuiltIn.undef_ushort_array_strategy_goal.undef_ushort_array_strategy3
  pre_process_default
  simp only [sizeof_ushort]
  pureIntros
  subst_vars
  sep_apply (proofRules.UShortArray.undef_seg_split_to_undef_missing_i p x x y (by omega))
  sep_apply (proofRules.UShortArray.undef_missing_i_to_undef_seg_head p x y (by omega))
  all_goals (try cancel; wand_elim; pureIntros; subst_vars; try cancel; try entailer!; try exact fun _ h => h)

  all_goals (try exact fun _ h => h)

theorem undef_ushort_array_strategy4_correctness : SimpleC.Verification.BuiltIn.undef_ushort_array_strategy_goal.undef_ushort_array_strategy4 := by
  unfold SimpleC.Verification.BuiltIn.undef_ushort_array_strategy_goal.undef_ushort_array_strategy4
  pre_process_default
  simp only [sizeof_ushort]
  pureIntros
  subst_vars
  sep_apply (proofRules.UShortArray.undef_seg_split_to_undef_missing_i p x i y (by omega))
  all_goals (try cancel; wand_elim; pureIntros; subst_vars; try cancel; try entailer!)

theorem undef_ushort_array_strategy5_correctness : SimpleC.Verification.BuiltIn.undef_ushort_array_strategy_goal.undef_ushort_array_strategy5 := by
  unfold SimpleC.Verification.BuiltIn.undef_ushort_array_strategy_goal.undef_ushort_array_strategy5
  pre_process_default
  pureIntros
  subst_vars
  refine naive_C_Rules.toContext.derivable1_trans _ _ _ ?_ (proofRules.UShortArray.undef_missing_i_merge_to_undef_seg p x i y (by omega))
  entailer!

theorem undef_ushort_array_strategy6_correctness : SimpleC.Verification.BuiltIn.undef_ushort_array_strategy_goal.undef_ushort_array_strategy6 := by
  unfold SimpleC.Verification.BuiltIn.undef_ushort_array_strategy_goal.undef_ushort_array_strategy6
  pre_process_default
  pureIntros
  subst_vars
  sep_apply (proofRules.UShortArray.undef_seg_merge_to_undef_seg p x y z (by omega))
  all_goals (try cancel; wand_elim; pureIntros; subst_vars; try cancel; try entailer!; try exact fun _ h => h)

  all_goals (try exact fun _ h => h)

theorem undef_ushort_array_strategy7_correctness : SimpleC.Verification.BuiltIn.undef_ushort_array_strategy_goal.undef_ushort_array_strategy7 := by
  unfold SimpleC.Verification.BuiltIn.undef_ushort_array_strategy_goal.undef_ushort_array_strategy7
  pre_process_default
  pureIntros
  subst_vars
  sep_apply (proofRules.UShortArray.undef_seg_split_to_undef_seg p x y z (by omega))
  all_goals (try cancel; wand_elim; pureIntros; subst_vars; try cancel; try entailer!; try exact fun _ h => h)

  all_goals (try exact fun _ h => h)

theorem undef_ushort_array_strategy8_correctness : SimpleC.Verification.BuiltIn.undef_ushort_array_strategy_goal.undef_ushort_array_strategy8 := by
  unfold SimpleC.Verification.BuiltIn.undef_ushort_array_strategy_goal.undef_ushort_array_strategy8
  pre_process_default
  pureIntros
  subst_vars
  all_goals (try cancel; try entailer!)
  exact (proofRules.UShortArray.undef_seg_empty _ _).2

theorem undef_ushort_array_strategy9_correctness : SimpleC.Verification.BuiltIn.undef_ushort_array_strategy_goal.undef_ushort_array_strategy9 := by
  unfold SimpleC.Verification.BuiltIn.undef_ushort_array_strategy_goal.undef_ushort_array_strategy9
  pre_process_default
  pureIntros
  subst_vars
  sep_apply (proofRules.UShortArray.undef_full_to_undef_seg p n)
  all_goals (try cancel; wand_elim; pureIntros; subst_vars; try cancel; try entailer!; try exact fun _ h => h)

  all_goals (try exact fun _ h => h)

theorem undef_ushort_array_strategy10_correctness : SimpleC.Verification.BuiltIn.undef_ushort_array_strategy_goal.undef_ushort_array_strategy10 := by
  unfold SimpleC.Verification.BuiltIn.undef_ushort_array_strategy_goal.undef_ushort_array_strategy10
  pre_process_default
  pureIntros
  subst_vars
  all_goals (try cancel; try entailer!)
  all_goals exact (proofRules.UShortArray.undef_full_empty _).2

theorem undef_ushort_array_strategy11_correctness : SimpleC.Verification.BuiltIn.undef_ushort_array_strategy_goal.undef_ushort_array_strategy11 := by
  unfold SimpleC.Verification.BuiltIn.undef_ushort_array_strategy_goal.undef_ushort_array_strategy11
  pre_process_default
  pureIntros
  subst_vars
  rel_rw [proofRules.UShortArray.undef_seg_empty]
  all_goals (try cancel; wand_elim; pureIntros; subst_vars; try cancel; try entailer!; try exact fun _ h => h)

  all_goals (try exact fun _ h => h)

theorem undef_ushort_array_strategy12_correctness : SimpleC.Verification.BuiltIn.undef_ushort_array_strategy_goal.undef_ushort_array_strategy12 := by
  unfold SimpleC.Verification.BuiltIn.undef_ushort_array_strategy_goal.undef_ushort_array_strategy12
  pre_process_default
  all_goals (pureIntros; subst_vars; try cancel; try entailer!; try exact fun _ h => h)

  all_goals (try exact fun _ h => h)

theorem undef_ushort_array_strategy13_correctness : SimpleC.Verification.BuiltIn.undef_ushort_array_strategy_goal.undef_ushort_array_strategy13 := by
  unfold SimpleC.Verification.BuiltIn.undef_ushort_array_strategy_goal.undef_ushort_array_strategy13
  pre_process_default
  pureIntros
  subst_vars
  sep_apply (proofRules.UShortArray.undef_missing_i_to_undef_seg_head p x y (by omega))
  entailer!

theorem undef_ushort_array_strategy14_correctness : SimpleC.Verification.BuiltIn.undef_ushort_array_strategy_goal.undef_ushort_array_strategy14 := by
  unfold SimpleC.Verification.BuiltIn.undef_ushort_array_strategy_goal.undef_ushort_array_strategy14
  pre_process_default
  pureIntros
  have hi : i = y - 1 := by omega
  subst i
  sep_apply (proofRules.UShortArray.undef_missing_i_to_undef_seg_tail p x y (by omega))
  entailer!

theorem undef_ushort_array_strategy15_correctness : SimpleC.Verification.BuiltIn.undef_ushort_array_strategy_goal.undef_ushort_array_strategy15 := by
  unfold SimpleC.Verification.BuiltIn.undef_ushort_array_strategy_goal.undef_ushort_array_strategy15
  pre_process_default
  simp only [sizeof_ushort]
  pureIntros
  subst_vars
  sep_apply (proofRules.UShortArray.undef_full_split_to_undef_missing_i p 0 n (by omega))
  sep_apply (proofRules.UShortArray.undef_missing_i_to_undef_seg_head p 0 n (by omega))
  simp only [Int.zero_mul, Int.add_zero, Int.zero_add]
  cancel
  wand_elim
  pureIntros
  all_goals (try cancel; try entailer!; try exact fun _ h => ⟨by assumption, h⟩)

theorem undef_ushort_array_strategy16_correctness : SimpleC.Verification.BuiltIn.undef_ushort_array_strategy_goal.undef_ushort_array_strategy16 := by
  unfold SimpleC.Verification.BuiltIn.undef_ushort_array_strategy_goal.undef_ushort_array_strategy16
  pre_process_default

theorem undef_ushort_array_strategy17_correctness : SimpleC.Verification.BuiltIn.undef_ushort_array_strategy_goal.undef_ushort_array_strategy17 := by
  unfold SimpleC.Verification.BuiltIn.undef_ushort_array_strategy_goal.undef_ushort_array_strategy17
  pre_process_default

end SimpleC.Verification.BuiltIn.undef_ushort_array_strategy_proof
