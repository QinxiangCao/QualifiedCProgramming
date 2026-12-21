import SimpleC.SL.CommonAssertion.Derived

namespace SimpleC.SL.CommonAssertion.DerivedPredSig

open SimpleC.SL.CArch
open SimpleC.SL.Mem

-- Scalar stores now use the shared generic integer definitions directly.
theorem store_int_integer (Arch : CArchSig) (Endian : CEndianSig)
    (R : SeparationLogicSig) (p v : Int) :
    store_int Arch Endian R p v = store_integer Arch Endian R 4 4 p v := rfl

theorem store_int64_integer (Arch : CArchSig) (Endian : CEndianSig)
    (R : SeparationLogicSig) (p v : Int) :
    store_int64 Arch Endian R p v = store_integer Arch Endian R 8 4 p v := rfl

end SimpleC.SL.CommonAssertion.DerivedPredSig
