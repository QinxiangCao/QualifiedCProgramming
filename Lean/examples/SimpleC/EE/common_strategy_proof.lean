import SimpleC.EE.common_strategy_goal

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

namespace SimpleC.EE

open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC

local instance common_strategy_proofSacContext : SacContext := ⟨naive_C_Rules⟩

theorem common_strategy0_correctness : common_strategy0 := by
  pre_process_default

theorem common_strategy1_correctness : common_strategy1 := by
  pre_process_default

theorem common_strategy6_correctness : common_strategy6 := by
  pre_process_default
  entailer!
  wand_elim
  entailer!

theorem common_strategy3_correctness : common_strategy3 := by
  pre_process_default

theorem common_strategy7_correctness : common_strategy7 := by
  pre_process_default

theorem common_strategy8_correctness : common_strategy8 := by
  pre_process_default
  entailer!
  subst_vars
  entailer!

theorem common_strategy9_correctness : common_strategy9 := by
  pre_process_default
  exact naive_C_Rules.typed_poly_store_poly_undef_store _ _ _

theorem common_strategy10_correctness : common_strategy10 := by
  pre_process_default

theorem common_strategy11_correctness : common_strategy11 := by
  pre_process_default
  entailer!
  Intros_r y
  wand_elim
  entailer!
  have hxy : x = y := by assumption
  have hpq : p = q :=
    (show p = q ∨ q = p from by assumption).elim id Eq.symm
  subst y
  subst q
  exact naive_C_Rules.toContext.derivable1_refl _

theorem common_strategy12_correctness : common_strategy12 := by
  pre_process_default

theorem common_strategy13_correctness : common_strategy13 := by
  pre_process_default

theorem common_strategy14_correctness : common_strategy14 := by
  pre_process_default
  exact naive_C_Rules.typed_poly_store_poly_undef_store _ _ _

theorem common_strategy15_correctness : common_strategy15 := by
  pre_process_default
  entailer!
  wand_elim
  intro state hfalse
  exact False.elim hfalse

theorem common_strategy16_correctness : common_strategy16 := by
  pre_process_default
  entailer!
  wand_elim
  intro state hfalse
  exact False.elim hfalse

theorem common_strategy17_correctness : common_strategy17 := by
  pre_process_default
  entailer!
  wand_elim
  intro state hfalse
  exact False.elim hfalse

theorem common_strategy18_correctness : common_strategy18 := by
  pre_process_default

theorem common_strategy19_correctness : common_strategy19 := by
  pre_process_default
  have h : valid_object naive_C_Rules.Arch p (Int.ofNat 4) 4 ∧ valid_signed_value 4 x := by assumption
  have hv : (-2147483648 : Int) ≤ x ∧ x < 2147483648 := h.2
  have hr : INT_MIN ≤ x ∧ x ≤ INT_MAX := by
    change (-2147483648 : Int) ≤ x ∧ x ≤ 2147483647
    omega
  entailer!

theorem common_strategy20_correctness : common_strategy20 := by
  pre_process_default
  have h : valid_object naive_C_Rules.Arch p (Int.ofNat 4) 4 ∧ valid_signed_value 4 x := by assumption
  have hv : (-2147483648 : Int) ≤ x ∧ x < 2147483648 := h.2
  have hr : INT_MIN ≤ x ∧ x ≤ INT_MAX := by
    change (-2147483648 : Int) ≤ x ∧ x ≤ 2147483647
    omega
  entailer!

theorem common_strategy21_correctness : common_strategy21 := by
  pre_process_default
  have h : valid_object naive_C_Rules.Arch p (Int.ofNat 4) 4 ∧ valid_unsigned_value 4 x := by assumption
  have hv : (0 : Int) ≤ x ∧ x < 4294967296 := h.2
  have hr : 0 ≤ x ∧ x ≤ UINT_MAX := by
    change (0 : Int) ≤ x ∧ x ≤ 4294967295
    omega
  entailer!

theorem common_strategy22_correctness : common_strategy22 := by
  pre_process_default
  have h : valid_object naive_C_Rules.Arch p (Int.ofNat 4) 4 ∧ valid_unsigned_value 4 x := by assumption
  have hv : (0 : Int) ≤ x ∧ x < 4294967296 := h.2
  have hr : 0 ≤ x ∧ x ≤ UINT_MAX := by
    change (0 : Int) ≤ x ∧ x ≤ 4294967295
    omega
  entailer!

theorem common_strategy23_correctness : common_strategy23 := by
  unfold common_strategy23
  intro n
  pre_process_default
  entailer!
  have h := unsigned_Lastnbits_range x n (by omega)
  omega

theorem common_strategy36_correctness : common_strategy36 := by
  pre_process_default
  prop_apply (naive_C_Rules.valid_store_int64 p)
  Intros
  entailer!

theorem common_strategy37_correctness : common_strategy37 := by
  pre_process_default
  prop_apply (naive_C_Rules.valid_store_int64 p)
  Intros
  entailer!

theorem common_strategy38_correctness : common_strategy38 := by
  pre_process_default
  prop_apply (naive_C_Rules.valid_store_uint64 p)
  Intros
  entailer!

theorem common_strategy39_correctness : common_strategy39 := by
  pre_process_default
  prop_apply (naive_C_Rules.valid_store_uint64 p)
  Intros
  entailer!

theorem common_strategy46_correctness : common_strategy46 := by
  pre_process_default

theorem common_strategy47_correctness : common_strategy47 := by
  pre_process_default

end SimpleC.EE
