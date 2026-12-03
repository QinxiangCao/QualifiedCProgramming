import SimpleC.EE.ptr_array_strategy_goal

set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

namespace SimpleC.EE

open AUXLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC

local instance ptr_array_strategy_proofSacContext : SacContext := ⟨naive_C_Rules⟩

private noncomputable abbrev ptrArray := naive_C_Rules.PtrArray

theorem ptr_array_strategy1_correctness : ptr_array_strategy1 := by
  pre_process_default
  prop_apply (ptrArray.full_length p n l)
  Intros
  sep_apply (ptrArray.full_split_to_missing_i p i n l (0 : Int))
  all_goals try (constructor <;> omega)
  entailer!
  Intros_r v
  wand_elim
  entailer!
  subst v
  entailer!

theorem ptr_array_strategy4_correctness : ptr_array_strategy4 := by
  pre_process_default
  Intros
  subst_vars
  entailer!

theorem ptr_array_strategy5_correctness : ptr_array_strategy5 := by
  pre_process_default

theorem ptr_array_strategy6_correctness : ptr_array_strategy6 := by
  pre_process_default
  Intros
  subst_vars
  entailer!

theorem ptr_array_strategy7_correctness : ptr_array_strategy7 := by
  pre_process_default
  sep_apply (ptrArray.seg_split_to_missing_i p x i y l (0 : Int))
  all_goals try (constructor <;> omega)
  entailer!
  Intros_r_any
  wand_elim
  entailer!
  Intros
  subst_vars
  entailer!

theorem ptr_array_strategy8_correctness : ptr_array_strategy8 := by
  pre_process_default
  Intros
  subst_vars
  prop_apply (ptrArray.seg_length p x y l1)
  prop_apply (ptrArray.seg_length p y z l2)
  Intros
  sep_apply (ptrArray.seg_merge_to_seg p x y z l1 l2)
  all_goals try (constructor <;> omega)
  entailer!

theorem ptr_array_strategy9_correctness : ptr_array_strategy9 := by
  pre_process_default
  Intros
  subst_vars
  rename_i l1 l2 hlen
  prop_apply (ptrArray.seg_length p x z (l1 ++ l2))
  Intros
  rename_i htotal
  sep_apply (ptrArray.seg_split_to_seg p x y z (l1 ++ l2))
  all_goals try (constructor <;> omega)
  rw [← hlen]
  rw [sublist_app_exact1]
  have hbound : Zlength l1 <= z - x := by
    calc
      Zlength l1 <= Zlength (l1 ++ l2) := by simp [Zlength]
      _ = z - x := by simpa [Zlength] using htotal
  have hsplit :
      sublist (Zlength l1) (z - x) (l1 ++ l2) =
        sublist 0 (z - x - Zlength l1) l2 :=
    by simpa only [Int.sub_self] using
      sublist_split_app_r (lo := Zlength l1) (hi := z - x)
        (len := Zlength l1) l1 l2 rfl ⟨Int.le_refl _, hbound⟩
  rw [hsplit]
  have happ : Zlength (l1 ++ l2) = z - x := by
    simpa [Zlength] using htotal
  have htail : z - x - Zlength l1 = Zlength l2 := by
    symm
    simpa [Zlength, List.length_append] using
      congrArg (fun value => value - Zlength l1) happ
  rw [htail, sublist_self]
  entailer!

theorem ptr_array_strategy10_correctness : ptr_array_strategy10 := by
  pre_process_default
  Intros
  subst_vars
  simp only [SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.seg,
    SimpleC.SL.CommonAssertion.DerivedPredSig.store_array_rec]
  entailer!

theorem ptr_array_strategy13_correctness : ptr_array_strategy13 := by
  pre_process_default
  sep_apply (ptrArray.seg_shape_to_undef_seg p 0 m)
  sep_apply (ptrArray.undef_seg_merge_to_undef_full p 0 m n)
  all_goals try (constructor <;> omega)
  all_goals try omega
  change
    SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.undef_full
        ptrArray.elementStore (p + 0 * naive_C_Rules.Arch.ptr_size_Z) (n - 0) |--
      ptrArray.undef_full p n
  fold_arch
  conv in (p + 0 * _) => rw [Int.zero_mul, Int.add_zero]
  conv in (n - 0) => rw [Int.sub_zero]
  entailer!

theorem ptr_array_strategy2_correctness : ptr_array_strategy2 := by
  pre_process_default
  fold_arch
  sep_apply (ptrArray.missing_i_merge_to_full p i n (Znth i l (0 : Int)) l)
  all_goals try (constructor <;> omega)
  rw [replace_Znth_Znth]
  entailer!

theorem ptr_array_strategy11_correctness : ptr_array_strategy11 := by
  pre_process_default
  fold_arch
  sep_apply (ptrArray.missing_i_merge_to_seg p x i y (Znth (i - x) l (0 : Int)) l)
  all_goals try (constructor <;> omega)
  rw [replace_Znth_Znth]
  entailer!

theorem ptr_array_strategy3_correctness : ptr_array_strategy3 := by
  pre_process_default
  fold_arch
  sep_apply (ptrArray.missing_i_merge_to_full p i n v l)
  all_goals try (constructor <;> omega)
  entailer!

theorem ptr_array_strategy12_correctness : ptr_array_strategy12 := by
  pre_process_default
  fold_arch
  sep_apply (ptrArray.missing_i_merge_to_seg p x i y v l)
  all_goals try (constructor <;> omega)
  entailer!

end SimpleC.EE
