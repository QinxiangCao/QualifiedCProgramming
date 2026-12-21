import SimpleC.SL.PredModule.PredRulesSig
import SimpleC.SL.PredModule.ArrayPred
import Lean.PrivateName
import Lean.Util.CollectAxioms

set_option autoImplicit false
namespace PredRulesSigTests
open SimpleC.SL.PredModule
open SimpleC.SL.CArch
open SimpleC.SL.CommonAssertion
open SimpleC.SL.StoreAux
open SimpleC.SL.ArrayLib.ArrayLibSig

theorem same_rules (Arch : CArchSig) (Endian : CEndianSig) :
    CStoreRulesSig Arch Endian = SeparationLogicSig := rfl

def derived_signature : (Arch : CArchSig) → (Endian : CEndianSig) →
    (R : CStoreRulesSig Arch Endian) → DerivedPredSig Arch Endian R :=
  @CStoreRulesSig.derivedPredSig

def store_signature : (Arch : CArchSig) → (Endian : CEndianSig) →
    (R : CStoreRulesSig Arch Endian) →
    StoreLibSig Arch Endian R (CStoreRulesSig.derivedPredSig Arch Endian R) :=
  @CStoreRulesSig.storeLibSig

theorem alignment_signature : (R : CStoreRules32Sig) → (x v : Int) →
    R.derivable1 (DerivedPredSig.store_ptr Arch32 BigEndian R x v)
      (DerivedPredSig.store_align4_n Arch32 R 1) :=
  @CStoreRules32Sig.store_ptr_align4_32

-- The common base and array instances share exactly one Rules object, without
-- silently selecting the 32-bit default store facade for this 64-bit fixture.
theorem ptr64_array_size (R : CStoreRulesSig Arch64 LittleEndian) :
    (PtrArray Arch64 LittleEndian R
      (CStoreRulesSig.derivedPredSig Arch64 LittleEndian R)
      (CStoreRulesSig.storeLibSig Arch64 LittleEndian R)).sizeA = 8 := rfl

end PredRulesSigTests

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for name in #[`PredRulesSigTests.same_rules,
      `PredRulesSigTests.alignment_signature, `PredRulesSigTests.ptr64_array_size,
      `SimpleC.SL.PredModule.CStoreRules32Sig.store_ptr_align4_32] do
    match env.find? name with
    | some (.thmInfo _) => pure ()
    | _ => throwError "missing predicate Rules theorem: {name}"
  for name in #[`PredRulesSigTests.derived_signature, `PredRulesSigTests.store_signature] do
    match env.find? name with
    | some (.defnInfo _) => pure ()
    | _ => throwError "missing predicate Rules signature: {name}"
  let mut count := 0
  for (name, info) in env.constants.toList do
    let publicName := privateToUserName name
    if (`PredRulesSigTests).isPrefixOf publicName ||
        (`SimpleC.SL.PredModule.CStoreRulesSig).isPrefixOf publicName ||
        (`SimpleC.SL.PredModule.CStoreRules32Sig).isPrefixOf publicName then
      count := count + 1
      match info with
      | .axiomInfo _ => throwError "predicate Rules source axiom: {name}"
      | _ => pure ()
      for ax in (← collectAxioms name) do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} depends on unexpected axiom {ax}"
  unless count ≥ 10 do throwError "incomplete predicate Rules audit: {count}"
  logInfo m!"Predicate Rules base: {count} declarations audited, Arch64 array shares Rules"
