import SimpleC.Verification.BuiltIn.mixed_uint64_array_strategy_goal

set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

namespace SimpleC.Verification.BuiltIn.mixed_uint64_array_strategy_proof

variable [programVariables : SimpleC.SL.CNotation.CEnv]

open AUXLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC

local instance mixed_uint64_arrayStrategyProofSacContext : SacContext := { CRules := naive_C_Rules }


private noncomputable abbrev uint64Array := naive_C_Rules.UInt64Array

theorem mixed_uint64_array_strategy101_correctness : SimpleC.Verification.BuiltIn.mixed_uint64_array_strategy_goal.mixed_uint64_array_strategy101 := by
  unfold SimpleC.Verification.BuiltIn.mixed_uint64_array_strategy_goal.mixed_uint64_array_strategy101
  pre_process_default
  all_goals (prop_apply (uint64Array.mixed_full_Zlength p n l); entailer!)

theorem mixed_uint64_array_strategy102_correctness : SimpleC.Verification.BuiltIn.mixed_uint64_array_strategy_goal.mixed_uint64_array_strategy102 := by
  unfold SimpleC.Verification.BuiltIn.mixed_uint64_array_strategy_goal.mixed_uint64_array_strategy102
  pre_process_default
  all_goals (prop_apply (uint64Array.mixed_seg_Zlength p x y l); entailer!)

theorem mixed_uint64_array_strategy103_correctness : SimpleC.Verification.BuiltIn.mixed_uint64_array_strategy_goal.mixed_uint64_array_strategy103 := by
  unfold SimpleC.Verification.BuiltIn.mixed_uint64_array_strategy_goal.mixed_uint64_array_strategy103
  pre_process_default
  all_goals (prop_apply (uint64Array.mixed_missing_i_Zlength p i x y l); entailer!)

theorem mixed_uint64_array_strategy1_correctness : SimpleC.Verification.BuiltIn.mixed_uint64_array_strategy_goal.mixed_uint64_array_strategy1 := by
  unfold SimpleC.Verification.BuiltIn.mixed_uint64_array_strategy_goal.mixed_uint64_array_strategy1
  pre_process_default
  simp only [sizeof_uint64]
  prop_apply (uint64Array.mixed_full_Zlength p n l)
  Intros
  rename_i hlen
  sep_apply (uint64Array.mixed_full_split_to_mixed_missing_i p i n l none)
  all_goals try (constructor <;> omega)
  entailer!
  Intros_r v
  Intros_r v1
  Intros_r __default_app1_Z
  wand_elim
  pre_process_default
  rename_i hvalue heq
  have hindex : 0 <= i ∧ i < Zlength l := by omega
  have hindep := Znth_indep l i (none : Option Int) __default_app1_Z hindex
  have hznth : Znth i l (none : Option Int) = some v1 :=
    hindep.trans hvalue
  fold_arch
  simp only [SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_at,
    hznth]
  subst v
  entailer!

theorem mixed_uint64_array_strategy4_correctness : SimpleC.Verification.BuiltIn.mixed_uint64_array_strategy_goal.mixed_uint64_array_strategy4 := by
  unfold SimpleC.Verification.BuiltIn.mixed_uint64_array_strategy_goal.mixed_uint64_array_strategy4
  pre_process_default
  Intros
  subst_vars
  entailer!

theorem mixed_uint64_array_strategy5_correctness : SimpleC.Verification.BuiltIn.mixed_uint64_array_strategy_goal.mixed_uint64_array_strategy5 := by
  unfold SimpleC.Verification.BuiltIn.mixed_uint64_array_strategy_goal.mixed_uint64_array_strategy5
  pre_process_default

theorem mixed_uint64_array_strategy6_correctness : SimpleC.Verification.BuiltIn.mixed_uint64_array_strategy_goal.mixed_uint64_array_strategy6 := by
  unfold SimpleC.Verification.BuiltIn.mixed_uint64_array_strategy_goal.mixed_uint64_array_strategy6
  pre_process_default
  Intros
  subst_vars
  entailer!

theorem mixed_uint64_array_strategy7_correctness : SimpleC.Verification.BuiltIn.mixed_uint64_array_strategy_goal.mixed_uint64_array_strategy7 := by
  unfold SimpleC.Verification.BuiltIn.mixed_uint64_array_strategy_goal.mixed_uint64_array_strategy7
  pre_process_default
  simp only [sizeof_uint64]
  prop_apply (uint64Array.mixed_seg_Zlength p x y l)
  Intros
  rename_i hlen
  sep_apply (uint64Array.mixed_seg_split_to_mixed_missing_i p x i y l none)
  all_goals try (constructor <;> omega)
  entailer!
  Intros_r v
  Intros_r v1
  Intros_r __default_app1_Z
  wand_elim
  pre_process_default
  rename_i heq hvalue
  have hindex : 0 <= i - x ∧ i - x < Zlength l := by omega
  have hindep := Znth_indep l (i - x) (none : Option Int) __default_app1_Z hindex
  have hznth : Znth (i - x) l (none : Option Int) = some v1 :=
    hindep.trans heq.symm
  fold_arch
  simp only [SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_at,
    hznth]
  subst v
  entailer!

theorem mixed_uint64_array_strategy8_correctness : SimpleC.Verification.BuiltIn.mixed_uint64_array_strategy_goal.mixed_uint64_array_strategy8 := by
  unfold SimpleC.Verification.BuiltIn.mixed_uint64_array_strategy_goal.mixed_uint64_array_strategy8
  pre_process_default
  Intros
  subst_vars
  sep_apply (uint64Array.mixed_seg_merge_to_mixed_seg p x y z l1 l2)
  all_goals try (constructor <;> omega)
  entailer!

theorem mixed_uint64_array_strategy9_correctness : SimpleC.Verification.BuiltIn.mixed_uint64_array_strategy_goal.mixed_uint64_array_strategy9 := by
  unfold SimpleC.Verification.BuiltIn.mixed_uint64_array_strategy_goal.mixed_uint64_array_strategy9
  pre_process_default
  Intros
  subst_vars
  rename_i l1 l2 hlen
  prop_apply (uint64Array.mixed_seg_Zlength p x z (l1 ++ l2))
  Intros
  rename_i htotal
  sep_apply (uint64Array.mixed_seg_split_to_mixed_seg p x y z (l1 ++ l2))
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

theorem mixed_uint64_array_strategy10_correctness : SimpleC.Verification.BuiltIn.mixed_uint64_array_strategy_goal.mixed_uint64_array_strategy10 := by
  unfold SimpleC.Verification.BuiltIn.mixed_uint64_array_strategy_goal.mixed_uint64_array_strategy10
  pre_process_default
  Intros
  subst_vars
  simp only [SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_seg,
    SimpleC.SL.CommonAssertion.DerivedPredSig.store_array_rec]
  entailer!

theorem mixed_uint64_array_strategy13_correctness : SimpleC.Verification.BuiltIn.mixed_uint64_array_strategy_goal.mixed_uint64_array_strategy13 := by
  unfold SimpleC.Verification.BuiltIn.mixed_uint64_array_strategy_goal.mixed_uint64_array_strategy13
  pre_process_default
  simp only [sizeof_uint64]
  sep_apply (uint64Array.mixed_full_split_to_mixed_missing_i p i n l none)
  all_goals try (constructor <;> omega)
  entailer!
  wand_elim
  fold_arch
  cases hvalue : Znth i l (none : Option Int) with
  | none => entailer!
  | some value =>
      simp only [SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_at,
        hvalue] at *
      sep_apply (naive_C_Rules.store_uint64_undef_store_uint64 _ value)
      entailer!

theorem mixed_uint64_array_strategy2_correctness : SimpleC.Verification.BuiltIn.mixed_uint64_array_strategy_goal.mixed_uint64_array_strategy2 := by
  unfold SimpleC.Verification.BuiltIn.mixed_uint64_array_strategy_goal.mixed_uint64_array_strategy2
  pre_process_default
  simp only [sizeof_uint64]
  fold_arch
  rename_i hi0 hin heq hstore
  have hreplace : replace_Znth i (some v) l = l := by
    rw [heq]
    exact replace_Znth_Znth i l __default_app1_Z
  have hmerge := uint64Array.mixed_missing_i_merge_to_mixed_full
    p i n (some v) l (by constructor <;> omega)
  simp only [SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_at] at hmerge
  sep_apply hmerge
  rw [hreplace]
  entailer!

theorem mixed_uint64_array_strategy11_correctness : SimpleC.Verification.BuiltIn.mixed_uint64_array_strategy_goal.mixed_uint64_array_strategy11 := by
  unfold SimpleC.Verification.BuiltIn.mixed_uint64_array_strategy_goal.mixed_uint64_array_strategy11
  pre_process_default
  simp only [sizeof_uint64]
  fold_arch
  rename_i hxi hiy heq hstore
  have hreplace : replace_Znth (i - x) (some v) l = l := by
    rw [heq]
    exact replace_Znth_Znth (i - x) l __default_app1_Z
  have hmerge := uint64Array.mixed_missing_i_merge_to_mixed_seg
    p x i y (some v) l (by constructor <;> omega)
  simp only [SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_at] at hmerge
  sep_apply hmerge
  rw [hreplace]
  entailer!

theorem mixed_uint64_array_strategy3_correctness : SimpleC.Verification.BuiltIn.mixed_uint64_array_strategy_goal.mixed_uint64_array_strategy3 := by
  unfold SimpleC.Verification.BuiltIn.mixed_uint64_array_strategy_goal.mixed_uint64_array_strategy3
  pre_process_default
  simp only [sizeof_uint64]
  fold_arch
  have hmerge := uint64Array.mixed_missing_i_merge_to_mixed_full
    p i n (some v) l (by constructor <;> omega)
  simp only [SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_at] at hmerge
  sep_apply hmerge
  entailer!

theorem mixed_uint64_array_strategy14_correctness : SimpleC.Verification.BuiltIn.mixed_uint64_array_strategy_goal.mixed_uint64_array_strategy14 := by
  unfold SimpleC.Verification.BuiltIn.mixed_uint64_array_strategy_goal.mixed_uint64_array_strategy14
  pre_process_default
  fold_arch
  have hmerge := uint64Array.mixed_missing_i_merge_to_mixed_full
    p i n none l (by constructor <;> omega)
  simp only [SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_at] at hmerge
  sep_apply_right hmerge
  entailer!

theorem mixed_uint64_array_strategy12_correctness : SimpleC.Verification.BuiltIn.mixed_uint64_array_strategy_goal.mixed_uint64_array_strategy12 := by
  unfold SimpleC.Verification.BuiltIn.mixed_uint64_array_strategy_goal.mixed_uint64_array_strategy12
  pre_process_default
  simp only [sizeof_uint64]
  fold_arch
  have hmerge := uint64Array.mixed_missing_i_merge_to_mixed_seg
    p x i y (some v) l (by constructor <;> omega)
  simp only [SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_at] at hmerge
  sep_apply hmerge
  entailer!

theorem mixed_uint64_array_strategy15_correctness : SimpleC.Verification.BuiltIn.mixed_uint64_array_strategy_goal.mixed_uint64_array_strategy15 := by
  unfold SimpleC.Verification.BuiltIn.mixed_uint64_array_strategy_goal.mixed_uint64_array_strategy15
  pre_process_default
  simp only [sizeof_uint64]
  sep_apply (uint64Array.undef_missing_i_to_mixed_missing_i p i 0 n)
  fold_arch
  have hmerge := uint64Array.mixed_missing_i_merge_to_mixed_full
    p i n (some v) (repeat_Z none n) (by constructor <;> omega)
  simp only [SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_at] at hmerge
  simp only [Int.sub_zero]
  refine naive_C_Rules.toContext.derivable1_trans _ _ _ ?_ hmerge
  entailer!

theorem mixed_uint64_array_strategy16_correctness : SimpleC.Verification.BuiltIn.mixed_uint64_array_strategy_goal.mixed_uint64_array_strategy16 := by
  unfold SimpleC.Verification.BuiltIn.mixed_uint64_array_strategy_goal.mixed_uint64_array_strategy16
  pre_process_default
  simp only [sizeof_uint64]
  sep_apply (uint64Array.undef_missing_i_to_mixed_missing_i p i x y)
  fold_arch
  have hmerge := uint64Array.mixed_missing_i_merge_to_mixed_seg
    p x i y (some v) (repeat_Z none (y - x)) (by constructor <;> omega)
  simp only [SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixed_at] at hmerge
  refine naive_C_Rules.toContext.derivable1_trans _ _ _ ?_ hmerge
  entailer!

theorem mixed_uint64_array_strategy104_correctness : SimpleC.Verification.BuiltIn.mixed_uint64_array_strategy_goal.mixed_uint64_array_strategy104 := by
  unfold SimpleC.Verification.BuiltIn.mixed_uint64_array_strategy_goal.mixed_uint64_array_strategy104
  pre_process_default
  sep_apply (uint64Array.mixed_full_to_undef_full p n l)
  cancel

end SimpleC.Verification.BuiltIn.mixed_uint64_array_strategy_proof
