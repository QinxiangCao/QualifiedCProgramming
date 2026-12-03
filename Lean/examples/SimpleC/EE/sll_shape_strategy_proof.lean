import SimpleC.EE.sll_shape_strategy_goal

set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

namespace SimpleC.EE

open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC

local instance sll_shape_strategy_proofSacContext : SacContext := ⟨naive_C_Rules⟩

private theorem ne_zero_of_or {p : Int} (h : p ≠ 0 ∨ 0 ≠ p) : p ≠ 0 := by
  rcases h with h | h
  · exact h
  · exact fun hp => h hp.symm

private theorem eq_zero_of_or {p : Int} (h : p = 0 ∨ 0 = p) : p = 0 := by
  rcases h with h | h
  · exact h
  · exact h.symm

private theorem lseg_len1_raw (x a y : Int) (hx : x ≠ NULL)
    (hInt : valid_object naive_C_Rules.Arch (data_addr x) 4 4 ∧ valid_signed_value 4 a)
    (hPtr : valid_object naive_C_Rules.Arch (next_addr x)
        (DerivedPredSig.sizeof_front_end_type naive_C_Rules.Arch FET_ptr) naive_C_Rules.Arch.ptr_align ∧
      valid_ptr_value naive_C_Rules.Arch y) :
    store_bytes_Z naive_C_Rules.Endian naive_C_Rules.toSeparationLogicSig (data_addr x) 4 a **
      store_bytes_Z naive_C_Rules.Endian naive_C_Rules.toSeparationLogicSig (next_addr x)
        (DerivedPredSig.sizeof_front_end_type naive_C_Rules.Arch FET_ptr).toNat y |-- lseg x y := by
  have hIntStore :
      store_bytes_Z naive_C_Rules.Endian naive_C_Rules.toSeparationLogicSig (data_addr x) 4 a |--
        naive_C_Rules.poly_store FET_int (data_addr x) a :=
    coq_prop_andp_right naive_C_Rules _ _ _ (naive_C_Rules.toContext.derivable1_refl _) hInt
  have hPtrStore :
      store_bytes_Z naive_C_Rules.Endian naive_C_Rules.toSeparationLogicSig (next_addr x)
        (DerivedPredSig.sizeof_front_end_type naive_C_Rules.Arch FET_ptr).toNat y |--
        naive_C_Rules.poly_store FET_ptr (next_addr x) y :=
    coq_prop_andp_right naive_C_Rules _ _ _ (naive_C_Rules.toContext.derivable1_refl _) hPtr
  exact naive_C_Rules.toContext.derivable1_trans _ _ _
    (naive_C_Rules.toContext.derivable1_sepcon_mono _ _ _ _ hIntStore hPtrStore)
    (lseg_len1 x a y hx)

theorem sll_shape_strategy3_correctness : sll_shape_strategy3 := by
  pre_process_default
  sep_apply (listrep_zero 0 rfl)
  entailer!

theorem sll_shape_strategy4_correctness : sll_shape_strategy4 := by
  pre_process_default
  unfold listrep
  Exists ([] : List Int)
  simp only [sll]
  entailer!

theorem sll_shape_strategy5_correctness : sll_shape_strategy5 := by
  pre_process_default
  rename_i hpOr
  have hp := eq_zero_of_or hpOr
  entailer!
  wand_elim
  subst p
  unfold listrep
  Exists ([] : List Int)
  simp only [sll]
  entailer!

theorem sll_shape_strategy14_correctness : sll_shape_strategy14 := by
  pre_process_default
  rename_i p
  entailer!
  unfold lseg
  Exists ([] : List Int)
  simp only [sllseg]
  entailer!

theorem sll_shape_strategy15_correctness : sll_shape_strategy15 := by
  pre_process_default
  rename_i q p
  Split
  · Left
    unfold lseg
    Exists ([] : List Int)
    simp only [sllseg]
    entailer!
  · Right
    unfold lseg
    Exists ([] : List Int)
    simp only [sllseg]
    entailer!

theorem sll_shape_strategy23_correctness : sll_shape_strategy23 := by
  pre_process_default
  rename_i p
  unfold lseg
  Exists ([] : List Int)
  simp only [sllseg]
  entailer!

theorem sll_shape_strategy6_correctness : sll_shape_strategy6 := by
  pre_process_default
  rename_i hpOr
  have hp := eq_zero_of_or hpOr
  sep_apply (listrep_zero p hp)
  entailer!

theorem sll_shape_strategy10_correctness : sll_shape_strategy10 := by
  pre_process_default
  sep_apply (lseg_listrep p q)
  entailer!

theorem sll_shape_strategy16_correctness : sll_shape_strategy16 := by
  pre_process_default
  rename_i hqOr hptr
  have hq := ne_zero_of_or hqOr
  entailer!
  pre_process_default
  rename_i h
  pre_process_default
  rename_i hInt
  sep_apply (lseg_len1_raw q h z hq hInt hptr)
  sep_apply (lseg_lseg p q z)
  entailer!

theorem sll_shape_strategy21_correctness : sll_shape_strategy21 := by
  pre_process_default
  subst q
  unfold listrep lseg
  Intros l
  Exists l
  induction l generalizing p with
  | nil =>
      simp only [sll, sllseg]
      entailer!
  | cons a l ih =>
      simp only [sll, sllseg]
      Intros y
      Exists y
      sep_apply (ih y)
      entailer!

theorem sll_shape_strategy11_correctness : sll_shape_strategy11 := by
  pre_process_default
  rename_i hpOr
  have hp := ne_zero_of_or hpOr
  Split
  · Left
    entailer!
    pre_process_default
    rename_i x y
    pre_process_default
    rename_i hInt hPtr
    sep_apply (lseg_len1_raw p x y hp hInt hPtr)
    sep_apply (lseg_listrep p y)
    entailer!
  · Right
    entailer!
    pre_process_default
    rename_i x y
    pre_process_default
    rename_i hInt hPtr
    sep_apply (lseg_len1_raw p x y hp hInt hPtr)
    sep_apply (lseg_listrep p y)
    entailer!

theorem sll_shape_strategy17_correctness : sll_shape_strategy17 := by
  pre_process_default
  rename_i hpOr hptr
  have hp := ne_zero_of_or hpOr
  entailer!
  pre_process_default
  rename_i x y z
  pre_process_default
  rename_i hInt hNext
  sep_apply (lseg_len1_raw p x y hp hInt hNext)
  sep_apply (lseg_lseg p y z)
  entailer!

theorem sll_shape_strategy18_correctness : sll_shape_strategy18 := by
  pre_process_default
  rename_i z
  sep_apply (lseg_lseg p q z)
  entailer!

theorem sll_shape_strategy19_correctness : sll_shape_strategy19 := by
  pre_process_default
  rename_i p
  unfold lseg
  Exists ([] : List Int)
  simp only [sllseg]
  entailer!

theorem sll_shape_strategy20_correctness : sll_shape_strategy20 := by
  pre_process_default
  subst_vars
  unfold lseg
  Exists ([] : List Int)
  simp only [sllseg]
  entailer!

theorem sll_shape_strategy7_correctness : sll_shape_strategy7 := by
  pre_process_default

theorem sll_shape_strategy8_correctness : sll_shape_strategy8 := by
  pre_process_default
  rename_i hpOr
  have hp := ne_zero_of_or hpOr
  sep_apply (listrep_nonzero p hp)
  Intros y a
  Exists a y
  entailer!
  rename_i q
  wand_elim
  pre_process_default

theorem sll_shape_strategy9_correctness : sll_shape_strategy9 := by
  pre_process_default
  rename_i hpOr
  have hp := ne_zero_of_or hpOr
  entailer!
  pre_process_default
  rename_i x y
  pre_process_default
  rename_i hInt hPtr
  sep_apply (lseg_len1_raw p x y hp hInt hPtr)
  sep_apply (lseg_listrep p y)
  entailer!

theorem sll_shape_strategy22_correctness : sll_shape_strategy22 := by
  pre_process_default
  rename_i hpqOr hpOr
  have hp := ne_zero_of_or hpOr
  have hpq : p ≠ q := by
    rcases hpqOr with hpq | hqp
    · exact hpq
    · exact fun h => hqp h.symm
  unfold lseg
  Intros l
  cases l with
  | nil =>
      simp only [sllseg]
      entailer!
  | cons a l =>
      simp only [sllseg]
      Intros y
      Exists a y
      Exists l
      entailer!
      rename_i v n
      wand_elim
      pre_process_default

end SimpleC.EE
