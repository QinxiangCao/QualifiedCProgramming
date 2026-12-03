import SimpleC.EE.undef_ptr_array_strategy_goal

set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

namespace SimpleC.EE

open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC

local instance undef_ptr_array_strategy_proofSacContext : SacContext := ⟨naive_C_Rules⟩

private noncomputable abbrev ptrArray := naive_C_Rules.PtrArray

theorem undef_ptr_array_strategy3_correctness : undef_ptr_array_strategy3 := by
  pre_process_default
  sep_apply (ptrArray.undef_seg_split_to_undef_seg p x (x + 1) y)
  all_goals try (constructor <;> omega)
  entailer!
  wand_elim
  rel_rw [ptrArray.undef_seg_unfold p x (x + 1) (by omega)]
  rel_rw [ptrArray.undef_seg_empty]
  entailer!

theorem undef_ptr_array_strategy4_correctness : undef_ptr_array_strategy4 := by
  pre_process_default
  sep_apply (ptrArray.undef_seg_merge_to_undef_seg p x y z)
  all_goals try (constructor <;> omega)
  entailer!

theorem undef_ptr_array_strategy5_correctness : undef_ptr_array_strategy5 := by
  pre_process_default
  sep_apply (ptrArray.undef_seg_split_to_undef_seg p x y z)
  all_goals try (constructor <;> omega)
  entailer!

theorem undef_ptr_array_strategy6_correctness : undef_ptr_array_strategy6 := by
  pre_process_default
  Intros
  rename_i p x
  have hempty : emp |-- ptrArray.undef_seg p x x :=
    ((naive_C_Rules.toContext.logic_equiv_derivable1 _ _).mp
      (ptrArray.undef_seg_empty p x)).right
  sep_apply hempty
  entailer!

theorem undef_ptr_array_strategy7_correctness : undef_ptr_array_strategy7 := by
  pre_process_default
  sep_apply (ptrArray.undef_full_to_undef_seg p n)
  entailer!

theorem undef_ptr_array_strategy8_correctness : undef_ptr_array_strategy8 := by
  pre_process_default
  Intros
  rename_i p
  subst_vars
  have hempty : emp |-- ptrArray.undef_full p 0 :=
    ((naive_C_Rules.toContext.logic_equiv_derivable1 _ _).mp
      (ptrArray.undef_full_empty p)).right
  sep_apply hempty
  entailer!

theorem undef_ptr_array_strategy9_correctness : undef_ptr_array_strategy9 := by
  pre_process_default
  subst_vars
  rel_rw [ptrArray.undef_seg_empty]
  entailer!

theorem undef_ptr_array_strategy10_correctness : undef_ptr_array_strategy10 := by
  pre_process_default
  subst_vars
  entailer!

theorem undef_ptr_array_strategy2_correctness : undef_ptr_array_strategy2 := by
  pre_process_default
  fold_arch
  have hmerge := ptrArray.undef_missing_i_merge_to_undef_full
    p i n (by constructor <;> omega)
  dsimp only [DerivedPredSig.undef_store_ptr] at hmerge
  sep_apply hmerge
  entailer!

theorem undef_ptr_array_strategy1_correctness : undef_ptr_array_strategy1 := by
  pre_process_default
  sep_apply (ptrArray.undef_full_split_to_undef_missing_i p i n)
  all_goals try (constructor <;> omega)
  entailer!
  wand_elim
  pre_process_default

end SimpleC.EE
