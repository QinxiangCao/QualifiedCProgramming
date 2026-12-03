import SimpleC.SL.CommonAssertion

namespace FloatStoreBackendTests

open SimpleC.SL.CArch SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.FloatLib
open Flocq.IEEE754

variable (Arch : CArchSig) (Endian : CEndianSig) (CRules : SeparationLogicSig) (x : Int)

example : front_end_type_value FET_float = Binary.binary_float 24 128 := rfl
example : front_end_type_value FET_double = Binary.binary_float 53 1024 := rfl
example : front_end_type_value FET_long_double = Binary.binary_float 113 16384 := rfl

example : store_float Arch Endian CRules x
    (@Binary.B754_nan 24 128 true 17 (by decide +kernel)) =
    CRules.andp (CRules.coq_prop
      (valid_object Arch x 4 4 ∧ 0 ≤ (0xff800011 : Int) ∧ 0xff800011 ≤ Int.max_unsigned))
      (store_bytes_Z Endian CRules x 4 0xff800011) := rfl

example : store_double Arch Endian CRules x
    (@Binary.B754_zero 53 1024 true) =
    CRules.andp (CRules.coq_prop
      (valid_object Arch x 8 8 ∧ 0 ≤ (0x8000000000000000 : Int) ∧
        0x8000000000000000 ≤ CompCert.Int64.max_unsigned))
      (store_bytes_Z Endian CRules x 8 0x8000000000000000) := rfl

example : store_long_double Arch Endian CRules x
    (@Binary.B754_infinity 113 16384 false) =
    CRules.andp (CRules.coq_prop
      (valid_object Arch x 16 8 ∧ 0 ≤ (0x7fff0000000000000000000000000000 : Int) ∧
        0x7fff0000000000000000000000000000 ≤ max_unsigned_128))
      (store_bytes_Z Endian CRules x 16 0x7fff0000000000000000000000000000) := by
  have hb : bits_of_fp128 (@Binary.B754_infinity 113 16384 false) =
      0x7fff0000000000000000000000000000 := by decide +kernel
  simp only [store_long_double, bits_of_long_double_value, hb]

end FloatStoreBackendTests
