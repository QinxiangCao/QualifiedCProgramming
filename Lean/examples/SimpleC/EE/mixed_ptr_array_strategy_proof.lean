import SimpleC.EE.mixed_ptr_array_strategy_goal

set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

namespace SimpleC.EE

open AUXLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC

local instance mixed_ptr_array_strategy_proofSacContext : SacContext := ⟨naive_C_Rules⟩

private noncomputable abbrev ptrArray := naive_C_Rules.PtrArray

theorem mixed_ptr_array_strategy1_correctness : mixed_ptr_array_strategy1 := by
  pre_process_default
  prop_apply (ptrArray.mixed_full_Zlength p n l)
  Intros
  rename_i hlen
  sep_apply (ptrArray.mixed_full_split_to_mixed_missing_i p i n l none)
  all_goals try (constructor <;> omega)
  entailer!
  Intros_r v
  Intros_r v1
  Intros_r defaultValue
  wand_elim
  pre_process_default
  rename_i hvalue heq
  have hindex : 0 <= i ∧ i < Zlength l := by omega
  have hindep := Znth_indep l i (none : Option Int) defaultValue hindex
  have hznth : Znth i l (none : Option Int) = some v1 :=
    hindep.trans hvalue
  fold_arch
  simp only [SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixedstoreA,
    hznth]
  subst v
  entailer!

theorem mixed_ptr_array_strategy4_correctness : mixed_ptr_array_strategy4 := by
  pre_process_default
  Intros
  subst_vars
  entailer!

theorem mixed_ptr_array_strategy5_correctness : mixed_ptr_array_strategy5 := by
  pre_process_default

theorem mixed_ptr_array_strategy6_correctness : mixed_ptr_array_strategy6 := by
  pre_process_default
  Intros
  subst_vars
  entailer!

theorem mixed_ptr_array_strategy7_correctness : mixed_ptr_array_strategy7 := by
  pre_process_default
  prop_apply (ptrArray.mixed_seg_Zlength p x y l)
  Intros
  rename_i hlen
  sep_apply (ptrArray.mixed_seg_split_to_mixed_missing_i p x i y l none)
  all_goals try (constructor <;> omega)
  entailer!
  Intros_r v
  Intros_r v1
  Intros_r defaultValue
  wand_elim
  pre_process_default
  rename_i heq hvalue
  have hindex : 0 <= i - x ∧ i - x < Zlength l := by omega
  have hindep := Znth_indep l (i - x) (none : Option Int) defaultValue hindex
  have hznth : Znth (i - x) l (none : Option Int) = some v1 :=
    hindep.trans heq.symm
  fold_arch
  simp only [SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixedstoreA,
    hznth]
  subst v
  entailer!

theorem mixed_ptr_array_strategy8_correctness : mixed_ptr_array_strategy8 := by
  pre_process_default
  Intros
  subst_vars
  sep_apply (ptrArray.mixed_seg_merge_to_mixed_seg p x y z l1 l2)
  all_goals try (constructor <;> omega)
  entailer!

theorem mixed_ptr_array_strategy9_correctness : mixed_ptr_array_strategy9 := by
  pre_process_default
  Intros
  subst_vars
  rename_i l1 l2 hlen
  prop_apply (ptrArray.mixed_seg_Zlength p x z (l1 ++ l2))
  Intros
  rename_i htotal
  sep_apply (ptrArray.mixed_seg_split_to_mixed_seg p x y z (l1 ++ l2))
  all_goals try (constructor <;> omega)
  rw [← hlen, sublist_app_exact1]
  have hbound : Zlength l1 <= z - x := by
    calc
      Zlength l1 <= Zlength (l1 ++ l2) := by simp [Zlength]
      _ = z - x := htotal
  have hsplit :
      sublist (Zlength l1) (z - x) (l1 ++ l2) =
        sublist 0 (z - x - Zlength l1) l2 := by
    simpa only [Int.sub_self] using
      sublist_split_app_r (lo := Zlength l1) (hi := z - x)
        (len := Zlength l1) l1 l2 rfl ⟨Int.le_refl _, hbound⟩
  rw [hsplit]
  have htail : z - x - Zlength l1 = Zlength l2 := by
    rw [← htotal]
    simp [Zlength]
  rw [htail, sublist_self]
  entailer!

theorem mixed_ptr_array_strategy10_correctness : mixed_ptr_array_strategy10 := by
  pre_process_default
  Intros
  subst_vars
  simp only [SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_seg,
    SimpleC.SL.CommonAssertion.DerivedPredSig.store_array_rec]
  entailer!

theorem mixed_ptr_array_strategy13_correctness : mixed_ptr_array_strategy13 := by
  pre_process_default
  sep_apply (ptrArray.mixed_full_split_to_mixed_missing_i p i n l none)
  all_goals try (constructor <;> omega)
  entailer!
  wand_elim
  fold_arch
  cases hvalue : Znth i l (none : Option Int) with
  | none => entailer!
  | some value =>
      simp only [SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixedstoreA,
        hvalue] at *
      sep_apply (naive_C_Rules.store_ptr_undef_store_ptr _ value)
      entailer!

theorem mixed_ptr_array_strategy2_correctness : mixed_ptr_array_strategy2 := by
  pre_process_default
  fold_arch
  rename_i hi0 hin heq hstore
  have hreplace : replace_Znth i (some v) l = l := by
    rw [heq]
    exact replace_Znth_Znth i l defaultValue
  have hmerge := ptrArray.mixed_missing_i_merge_to_mixed_full
    p i n (some v) l (by constructor <;> omega)
  simp only [SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixedstoreA] at hmerge
  sep_apply hmerge
  rw [hreplace]
  entailer!

theorem mixed_ptr_array_strategy11_correctness : mixed_ptr_array_strategy11 := by
  pre_process_default
  fold_arch
  rename_i hxi hiy heq hstore
  have hreplace : replace_Znth (i - x) (some v) l = l := by
    rw [heq]
    exact replace_Znth_Znth (i - x) l defaultValue
  have hmerge := ptrArray.mixed_missing_i_merge_to_mixed_seg
    p x i y (some v) l (by constructor <;> omega)
  simp only [SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixedstoreA] at hmerge
  sep_apply hmerge
  rw [hreplace]
  entailer!

theorem mixed_ptr_array_strategy17_correctness : mixed_ptr_array_strategy17 := by
  pre_process_default
  sep_apply (ptrArray.mixed_full_to_undef_full p n l)
  entailer!

theorem mixed_ptr_array_strategy3_correctness : mixed_ptr_array_strategy3 := by
  pre_process_default
  fold_arch
  have hmerge := ptrArray.mixed_missing_i_merge_to_mixed_full
    p i n (some v) l (by constructor <;> omega)
  simp only [SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixedstoreA] at hmerge
  sep_apply hmerge
  entailer!

theorem mixed_ptr_array_strategy15_correctness : mixed_ptr_array_strategy15 := by
  pre_process_default
  fold_arch
  have hmerge := ptrArray.mixed_missing_i_merge_to_mixed_full
    p i n none l (by constructor <;> omega)
  simp only [SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixedstoreA] at hmerge
  dsimp only [DerivedPredSig.undef_store_ptr] at hmerge
  sep_apply hmerge
  entailer!

theorem mixed_ptr_array_strategy12_correctness : mixed_ptr_array_strategy12 := by
  pre_process_default
  fold_arch
  have hmerge := ptrArray.mixed_missing_i_merge_to_mixed_seg
    p x i y (some v) l (by constructor <;> omega)
  simp only [SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixedstoreA] at hmerge
  sep_apply hmerge
  entailer!

theorem mixed_ptr_array_strategy16_correctness : mixed_ptr_array_strategy16 := by
  pre_process_default
  sep_apply (ptrArray.undef_missing_i_to_mixed_missing_i p i 0 n)
  prop_apply (ptrArray.mixed_missing_i_Zlength p i 0 n
    (List.replicate (n - 0).toNat none))
  Intros
  rename_i hbaseLength
  let base : List (Option Int) := List.replicate (n - 0).toNat none
  let result := replace_Znth i (some v) base
  have hbaseLength' : Zlength base = n := by
    simpa [base] using hbaseLength
  have hiBase : 0 <= i ∧ i < Zlength base := by omega
  fold_arch
  have hmerge := ptrArray.mixed_missing_i_merge_to_mixed_full
    p i n (some v) base (by constructor <;> omega)
  simp only [SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixedstoreA] at hmerge
  sep_apply hmerge
  Exists result
  entailer!
  · exact Znth_replace_Znth_Same defaultValue base i (some v) hiBase
  · constructor
    · exact Znth_replace_Znth_Same none base i (some v) hiBase
    · intro m hm hne
      rw [Zlength_replace_Znth] at hm
      rw [Znth_replace_Znth_Diff none base i m (some v) hiBase hm (Ne.symm hne)]
      simp [base, Znth_repeat]

end SimpleC.EE
