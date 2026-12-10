import SimpleC.EE.test_code_verify.gmp_model
namespace SimpleC.EE.test_code_verify.di_model
open SimpleC.EE.test_code_verify.gmp_model
open SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC CoqZ
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩
def GMP_DIV_FLOOR : Int := 0
def GMP_DIV_CEIL : Int := 1
def GMP_DIV_TRUNC : Int := 2
def mpz_div_qr_math_trunc (mode zn zd qv rv : Int) : Prop :=
  zd ≠ 0 ∧ mode = GMP_DIV_TRUNC ∧ zn = qv * zd + rv ∧ Z.abs rv < Z.abs zd ∧ (rv = 0 ∨ same_sign rv zn)
def mpz_div_qr_math_floor (mode zn zd qv rv : Int) : Prop :=
  zd ≠ 0 ∧ mode = GMP_DIV_FLOOR ∧ zn = qv * zd + rv ∧ Z.abs rv < Z.abs zd ∧ (rv = 0 ∨ same_sign rv zd)
def mpz_div_qr_math_ceil (mode zn zd qv rv : Int) : Prop :=
  zd ≠ 0 ∧ mode = GMP_DIV_CEIL ∧ zn = qv * zd + rv ∧ Z.abs rv < Z.abs zd ∧ (rv = 0 ∨ same_sign rv (-zd))
def mpz_div_qr_math (mode zn zd qv rv : Int) : Prop :=
  mpz_div_qr_math_trunc mode zn zd qv rv ∨ mpz_div_qr_math_floor mode zn zd qv rv ∨ mpz_div_qr_math_ceil mode zn zd qv rv
def mpz_div_qr_ret_ok (rn rv : Int) : Prop := (rn = 0 → rv = 0) ∧ (rn ≠ 0 → rv ≠ 0)
noncomputable def optional_store_Z (x z : Int) : Assertion :=
  naive_C_Rules.orp (“ x = 0 ” && emp) (“ x ≠ 0 ” && store_Z x z)
end SimpleC.EE.test_code_verify.di_model
