import SimpleC.EE.undef_uint_array_strategy_goal

set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

namespace SimpleC.EE

open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC

local instance undef_uint_array_strategy_proofSacContext : SacContext := ⟨naive_C_Rules⟩

private noncomputable abbrev uintArray := naive_C_Rules.UIntArray
private noncomputable abbrev intArray := naive_C_Rules.IntArray

theorem undef_uint_array_strategy1_correctness : undef_uint_array_strategy1 := by
  pre_process_default
  sep_apply (uintArray.undef_full_split_to_undef_missing_i p i n)
  all_goals try (constructor <;> omega)
  entailer!
  wand_elim
  pre_process_default

theorem undef_uint_array_strategy7_correctness : undef_uint_array_strategy7 := by
  pre_process_default
  sep_apply (uintArray.undef_full_to_undef_seg p n)
  entailer!

theorem undef_uint_array_strategy8_correctness : undef_uint_array_strategy8 := by
  pre_process_default
  rename_i p
  subst_vars
  have hempty : emp |-- uintArray.undef_full p 0 :=
    ((naive_C_Rules.toContext.logic_equiv_derivable1 _ _).mp
      (uintArray.undef_full_empty p)).right
  sep_apply hempty
  entailer!

theorem undef_uint_array_strategy9_correctness : undef_uint_array_strategy9 := by
  pre_process_default
  subst_vars
  rel_rw [uintArray.undef_seg_empty]
  entailer!

theorem undef_uint_array_strategy10_correctness : undef_uint_array_strategy10 := by
  pre_process_default
  subst_vars
  entailer!

theorem undef_uint_array_strategy11_correctness : undef_uint_array_strategy11 := by
  pre_process_default
  sep_apply (intArray.undef_full_split_to_undef_missing_i p i n)
  all_goals try (constructor <;> omega)
  entailer!
  wand_elim
  pre_process_default

theorem undef_uint_array_strategy13_correctness : undef_uint_array_strategy13 := by
  pre_process_default
  sep_apply (intArray.undef_seg_split_to_undef_seg p x (x + 1) y)
  all_goals try (constructor <;> omega)
  entailer!
  wand_elim
  rel_rw [intArray.undef_seg_unfold p x (x + 1) (by omega)]
  rel_rw [intArray.undef_seg_empty]
  entailer!

theorem undef_uint_array_strategy2_correctness : undef_uint_array_strategy2 := by
  pre_process_default
  have hmerge := uintArray.undef_missing_i_merge_to_undef_full
    p i n (by constructor <;> omega)
  have hmerge' :
      ((“ SimpleC.SL.CommonAssertion.DerivedPredSig.valid_object
            naive_C_Rules.Arch
            (p + i * sizeof_front_end_type FET_uint) 4 4 ” &&
          SimpleC.SL.CommonAssertion.DerivedPredSig.undef_store_bytes
            naive_C_Rules.toSeparationLogicSig
            (p + i * sizeof_front_end_type FET_uint) 4) **
        uintArray.undef_missing_i p i 0 n) |-- uintArray.undef_full p n := hmerge
  sep_apply hmerge'
  entailer!

theorem undef_uint_array_strategy3_correctness : undef_uint_array_strategy3 := by
  pre_process_default
  sep_apply (uintArray.undef_seg_split_to_undef_seg p x (x + 1) y)
  all_goals try (constructor <;> omega)
  entailer!
  wand_elim
  rel_rw [uintArray.undef_seg_unfold p x (x + 1) (by omega)]
  rel_rw [uintArray.undef_seg_empty]
  entailer!

theorem undef_uint_array_strategy12_correctness : undef_uint_array_strategy12 := by
  pre_process_default
  have hmerge := intArray.undef_missing_i_merge_to_undef_full
    p i n (by constructor <;> omega)
  have hmerge' :
      ((“ SimpleC.SL.CommonAssertion.DerivedPredSig.valid_object
            naive_C_Rules.Arch
            (p + i * sizeof_front_end_type FET_int) 4 4 ” &&
          SimpleC.SL.CommonAssertion.DerivedPredSig.undef_store_bytes
            naive_C_Rules.toSeparationLogicSig
            (p + i * sizeof_front_end_type FET_int) 4) **
        intArray.undef_missing_i p i 0 n) |-- intArray.undef_full p n := hmerge
  sep_apply hmerge'
  entailer!

theorem undef_uint_array_strategy14_correctness : undef_uint_array_strategy14 := by
  pre_process_default
  sep_apply (intArray.undef_seg_merge_to_undef_seg p x y z)
  all_goals try (constructor <;> omega)
  entailer!

theorem undef_uint_array_strategy4_correctness : undef_uint_array_strategy4 := by
  pre_process_default
  sep_apply (uintArray.undef_seg_merge_to_undef_seg p x y z)
  all_goals try (constructor <;> omega)
  entailer!

theorem undef_uint_array_strategy17_correctness : undef_uint_array_strategy17 := by
  pre_process_default
  sep_apply (intArray.undef_full_to_undef_seg p n)
  entailer!

theorem undef_uint_array_strategy18_correctness : undef_uint_array_strategy18 := by
  pre_process_default
  rename_i p
  subst_vars
  have hempty : emp |-- intArray.undef_full p 0 :=
    ((naive_C_Rules.toContext.logic_equiv_derivable1 _ _).mp
      (intArray.undef_full_empty p)).right
  sep_apply hempty
  entailer!

theorem undef_uint_array_strategy19_correctness : undef_uint_array_strategy19 := by
  pre_process_default
  subst_vars
  rel_rw [intArray.undef_seg_empty]
  entailer!

theorem undef_uint_array_strategy20_correctness : undef_uint_array_strategy20 := by
  pre_process_default
  subst_vars
  entailer!

theorem undef_uint_array_strategy5_correctness : undef_uint_array_strategy5 := by
  pre_process_default
  sep_apply (uintArray.undef_seg_split_to_undef_seg p x y z)
  all_goals try (constructor <;> omega)
  entailer!

theorem undef_uint_array_strategy15_correctness : undef_uint_array_strategy15 := by
  pre_process_default
  sep_apply (intArray.undef_seg_split_to_undef_seg p x y z)
  all_goals try (constructor <;> omega)
  entailer!

theorem undef_uint_array_strategy6_correctness : undef_uint_array_strategy6 := by
  pre_process_default
  rename_i p x
  have hempty : emp |-- uintArray.undef_seg p x x :=
    ((naive_C_Rules.toContext.logic_equiv_derivable1 _ _).mp
      (uintArray.undef_seg_empty p x)).right
  sep_apply hempty
  entailer!

theorem undef_uint_array_strategy16_correctness : undef_uint_array_strategy16 := by
  pre_process_default
  rename_i p x
  have hempty : emp |-- intArray.undef_seg p x x :=
    ((naive_C_Rules.toContext.logic_equiv_derivable1 _ _).mp
      (intArray.undef_seg_empty p x)).right
  sep_apply hempty
  entailer!

theorem undef_uint_array_strategy21_correctness : undef_uint_array_strategy21 := by
  pre_process_default
  sep_apply (uintArray.undef_full_split_to_undef_seg p 1 n)
  all_goals try (constructor <;> omega)
  entailer!
  rw [show (1 : Int) = 0 + 1 by omega]
  try rel_rw [uintArray.undef_seg_unfold p 0 (0 + 1) (by omega)]
  all_goals try omega
  rw [Int.zero_mul]
  try rel_rw [uintArray.undef_seg_empty p (0 + 1)]
  simp only [store_undef_array_rec, Int.zero_add, Int.add_zero, Int.zero_mul] at *
  simp only [undef_store_bytes, store_bytes_noninit]
  entailer!
  pre_process_default

theorem undef_uint_array_strategy22_correctness : undef_uint_array_strategy22 := by
  pre_process_default
  sep_apply (intArray.undef_full_split_to_undef_seg p 1 n)
  all_goals try (constructor <;> omega)
  entailer!
  rw [show (1 : Int) = 0 + 1 by omega]
  try rel_rw [intArray.undef_seg_unfold p 0 (0 + 1) (by omega)]
  all_goals try omega
  rw [Int.zero_mul]
  try rel_rw [intArray.undef_seg_empty p (0 + 1)]
  simp only [store_undef_array_rec, Int.zero_add, Int.add_zero, Int.zero_mul] at *
  simp only [undef_store_bytes, store_bytes_noninit]
  entailer!
  pre_process_default

end SimpleC.EE
