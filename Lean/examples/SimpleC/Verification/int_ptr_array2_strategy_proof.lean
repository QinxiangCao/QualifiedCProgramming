import SimpleC.Verification.int_ptr_array2_strategy_goal

set_option linter.unusedVariables false

namespace SimpleC.Verification.int_ptr_array2_strategy_proof

variable [programVariables : SimpleC.SL.CNotation.CEnv]

open AUXLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC

local instance int_ptr_array2StrategyProofSacContext : SacContext := { CRules := naive_C_Rules }
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩
private noncomputable abbrev proofRules : AggregateRules :=
  { naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian }
private theorem array_context_eq : proofRules.IntArray = naive_C_Rules.IntArray := rfl
private theorem ptr_array_context_eq : proofRules.IntPtrArray2 = naive_C_Rules.IntPtrArray2 := rfl



theorem int_ptr_array2_strategy1_correctness : SimpleC.Verification.int_ptr_array2_strategy_goal.int_ptr_array2_strategy1 := by
  unfold SimpleC.Verification.int_ptr_array2_strategy_goal.int_ptr_array2_strategy1
  simp only [array_context_eq, ptr_array_context_eq]
  pre_process
  prop_apply (naive_C_Rules.IntPtrArray2.full_Zlength p n rows)
  Intros_p hlen
  sep_apply (naive_C_Rules.IntPtrArray2.full_split_to_missing_i p i n rows (by omega))
  Intros row_ptr
  Exists row_ptr
  rw [Znth_indep rows i [] __default_app1_Z (by omega)]
  entailer!
  Intros_r v
  apply Automation.apply_sepcon_adjoint_rule
  entailer!
  subst_vars
  entailer!
  all_goals aesop

theorem int_ptr_array2_strategy4_correctness : SimpleC.Verification.int_ptr_array2_strategy_goal.int_ptr_array2_strategy4 := by
  unfold SimpleC.Verification.int_ptr_array2_strategy_goal.int_ptr_array2_strategy4
  pre_process
  entailer!
  subst_vars
  entailer!
  all_goals aesop

end SimpleC.Verification.int_ptr_array2_strategy_proof
