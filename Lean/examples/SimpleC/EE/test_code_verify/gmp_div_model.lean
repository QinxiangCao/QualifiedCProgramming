import SimpleC.EE.test_code_verify.gmp_model

namespace SimpleC.EE.test_code_verify.gmp_div_model

open SimpleC.EE.test_code_verify.gmp_model
open SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.SeparationLogicSig SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC CoqZ

local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩

-- Keep the C test's Coq-style names local to the imported model.
def Z.eqb (x y : Int) : Bool := decide (x = y)
def Z.b2z (b : Bool) : Int := if b then 1 else 0

-- GmpDiv.v: truncation follows the numerator, floor the divisor, and
-- ceiling the negated divisor. An exact quotient has zero remainder.
def mpz_div_qr_math (mode n d q r : Int) : Prop :=
  d ≠ 0 ∧ n = q * d + r ∧ |r| < |d| ∧
    ((mode = 2 ∧ (r = 0 ∨ same_sign r n)) ∨
     (mode = 0 ∧ (r = 0 ∨ same_sign r d)) ∨
     (mode = 1 ∧ (r = 0 ∨ same_sign r (-d))))

-- GmpDiv.v:128. The C return flag agrees with whether the remainder is zero.
def mpz_div_qr_ret_ok (rn rv : Int) : Prop :=
  (rn = 0 → rv = 0) ∧ (rn ≠ 0 → rv ≠ 0)

noncomputable def optional_store_Z [CEnv] (x z : Int) : Assertion :=
  (“ x = 0 ” && emp) || (“ x ≠ 0 ” && store_Z x z)

end SimpleC.EE.test_code_verify.gmp_div_model
