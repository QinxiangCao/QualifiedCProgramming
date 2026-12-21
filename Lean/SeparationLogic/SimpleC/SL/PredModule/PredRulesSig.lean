import SimpleC.SL.StoreAux

/-!
Common base for reusable predicates, corresponding to Coq `PredRulesSig.v`.
DerivedPredSig and StoreLibSig contain no additional abstract fields in Lean;
their definitions and proofs are derived from the same SeparationLogicSig.
Consequently this signature is an alias, not a second wrapper around Rules.

The architecture parameters of the alias are documentary, not a type-level
architecture check. Concrete stores must still use the explicit Arch/Endian
arguments below. A program's CEnv is independent of this memory-model layer.
-/
namespace SimpleC.SL.PredModule

open SimpleC.SL.CArch
open SimpleC.SL.CommonAssertion
open SimpleC.SL.StoreAux

abbrev CStoreRulesSig (_Arch : CArchSig) (_Endian : CEndianSig) :=
  SeparationLogicSig

namespace CStoreRulesSig

def derivedPredSig (Arch : CArchSig) (Endian : CEndianSig)
    (R : CStoreRulesSig Arch Endian) : DerivedPredSig Arch Endian R :=
  DerivedPredSig.canonical Arch Endian R

def storeLibSig (Arch : CArchSig) (Endian : CEndianSig)
    (R : CStoreRulesSig Arch Endian) :
    StoreLibSig Arch Endian R (derivedPredSig Arch Endian R) :=
  StoreLibSig.canonical Arch Endian R (derivedPredSig Arch Endian R)

end CStoreRulesSig

abbrev CStoreRules32Sig := CStoreRulesSig Arch32 BigEndian

namespace CStoreRules32Sig

/-- The extra Coq interface obligation is already derivable from Lean's stores. -/
theorem store_ptr_align4_32 (R : CStoreRules32Sig) (x v : Int) :
    R.derivable1 (DerivedPredSig.store_ptr Arch32 BigEndian R x v)
      (DerivedPredSig.store_align4_n Arch32 R 1) :=
  StoreLibSig.store_ptr_align4 (Arch := Arch32) (Endian := BigEndian) R x v rfl (by decide)

end CStoreRules32Sig
end SimpleC.SL.PredModule
