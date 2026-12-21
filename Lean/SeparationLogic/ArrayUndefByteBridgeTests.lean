import SimpleC.SL.ArrayUndefByteBridge
import Lean.PrivateName
import Lean.Util.CollectAxioms

open AUXLib
open SimpleC.SL.ArrayLib
open SimpleC.SL.ArrayLib.ArrayLibSig
open SimpleC.SL.ArrayLib.ArrayLibSig.ArrayUndefByteBridge
open SimpleC.SL.ArrayLibCore.ArrayLibCoreSig
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CArch
open SimpleC.SL.Mem
open SimpleC.SL.StoreAux
open Unifysl.LogicGenerator.demo932
open Lean Elab Command

namespace ArrayUndefByteBridgeTests

-- Exact complete binder types retain the Coq conversion, alignment and length
-- assumptions. There is no CEnv, shift axiom or concrete-layout parameter.
def signature_one :
    (Arch : CArchSig) → (Endian : CEndianSig) → (R : SeparationLogicSig) →
    (D : DerivedPredSig Arch Endian R) → (S : StoreLibSig Arch Endian R D) →
    (EC : ELEMENT_CELL Arch Endian R D S) → (p : addr) →
    R.logic_equiv ((⟨EC⟩ : ArrayFacade Arch Endian R D S).undef_full p 1)
      (EC.undef_cell p) := @undef_full_one

def signature_nat_to_bytes :
    (Arch : CArchSig) → (Endian : CEndianSig) → (R : SeparationLogicSig) →
    (D : DerivedPredSig Arch Endian R) → (S : StoreLibSig Arch Endian R D) →
    (EC : ELEMENT_CELL Arch Endian R D S) →
    (∀ p, R.derivable1 (EC.undef_cell p)
      ((UCharArray Arch Endian R D S).undef_full p EC.sizeA)) →
    (p : addr) → (n : Nat) →
    R.derivable1 ((⟨EC⟩ : ArrayFacade Arch Endian R D S).undef_full p (n : Int))
      ((UCharArray Arch Endian R D S).undef_full p ((n : Int) * EC.sizeA)) :=
  @undef_full_nat_to_uchar_full

def signature_bytes_to_nat :
    (Arch : CArchSig) → (Endian : CEndianSig) → (R : SeparationLogicSig) →
    (D : DerivedPredSig Arch Endian R) → (S : StoreLibSig Arch Endian R D) →
    (EC : ELEMENT_CELL Arch Endian R D S) → (alignA : Int) →
    0 < alignA → Z.modulo EC.sizeA alignA = 0 →
    (∀ p, Arch.aligned alignA p → R.derivable1
      ((UCharArray Arch Endian R D S).undef_full p EC.sizeA) (EC.undef_cell p)) →
    (p : addr) → (n : Nat) → Arch.aligned alignA p →
    R.derivable1 ((UCharArray Arch Endian R D S).undef_full p ((n : Int) * EC.sizeA))
      ((⟨EC⟩ : ArrayFacade Arch Endian R D S).undef_full p (n : Int)) :=
  @uchar_full_to_undef_full_nat

def signature_to_bytes :
    (Arch : CArchSig) → (Endian : CEndianSig) → (R : SeparationLogicSig) →
    (D : DerivedPredSig Arch Endian R) → (S : StoreLibSig Arch Endian R D) →
    (EC : ELEMENT_CELL Arch Endian R D S) →
    (∀ p, R.derivable1 (EC.undef_cell p)
      ((UCharArray Arch Endian R D S).undef_full p EC.sizeA)) →
    (p : addr) → (n : Int) → 0 ≤ n →
    R.derivable1 ((⟨EC⟩ : ArrayFacade Arch Endian R D S).undef_full p n)
      ((UCharArray Arch Endian R D S).undef_full p (n * EC.sizeA)) :=
  @undef_full_to_uchar_full

def signature_bytes_to_full :
    (Arch : CArchSig) → (Endian : CEndianSig) → (R : SeparationLogicSig) →
    (D : DerivedPredSig Arch Endian R) → (S : StoreLibSig Arch Endian R D) →
    (EC : ELEMENT_CELL Arch Endian R D S) → (alignA : Int) →
    0 < alignA → Z.modulo EC.sizeA alignA = 0 →
    (∀ p, Arch.aligned alignA p → R.derivable1
      ((UCharArray Arch Endian R D S).undef_full p EC.sizeA) (EC.undef_cell p)) →
    (p : addr) → (n : Int) → 0 ≤ n → Arch.aligned alignA p →
    R.derivable1 ((UCharArray Arch Endian R D S).undef_full p (n * EC.sizeA))
      ((⟨EC⟩ : ArrayFacade Arch Endian R D S).undef_full p n) :=
  @uchar_full_to_undef_full

def signature_facade_one :
    (Arch : CArchSig) → (Endian : CEndianSig) → (R : SeparationLogicSig) →
    (D : DerivedPredSig Arch Endian R) → (S : StoreLibSig Arch Endian R D) →
    (self : ArrayFacade Arch Endian R D S) → (p : addr) →
    R.logic_equiv (self.undef_full p 1) (self.undef_cell p) :=
  @ArrayFacade.undef_full_one

def signature_facade_nat_to_bytes :
    (Arch : CArchSig) → (Endian : CEndianSig) → (R : SeparationLogicSig) →
    (D : DerivedPredSig Arch Endian R) → (S : StoreLibSig Arch Endian R D) →
    (self : ArrayFacade Arch Endian R D S) →
    (∀ p, R.derivable1 (self.undef_cell p)
      ((UCharArray Arch Endian R D S).undef_full p self.sizeA)) →
    (p : addr) → (n : Nat) →
    R.derivable1 (self.undef_full p (n : Int))
      ((UCharArray Arch Endian R D S).undef_full p ((n : Int) * self.sizeA)) :=
  @ArrayFacade.undef_full_nat_to_uchar_full

def signature_facade_bytes_to_nat :
    (Arch : CArchSig) → (Endian : CEndianSig) → (R : SeparationLogicSig) →
    (D : DerivedPredSig Arch Endian R) → (S : StoreLibSig Arch Endian R D) →
    (self : ArrayFacade Arch Endian R D S) → (alignA : Int) →
    0 < alignA → Z.modulo self.sizeA alignA = 0 →
    (∀ p, Arch.aligned alignA p → R.derivable1
      ((UCharArray Arch Endian R D S).undef_full p self.sizeA) (self.undef_cell p)) →
    (p : addr) → (n : Nat) → Arch.aligned alignA p →
    R.derivable1 ((UCharArray Arch Endian R D S).undef_full p ((n : Int) * self.sizeA))
      (self.undef_full p (n : Int)) := @ArrayFacade.uchar_full_to_undef_full_nat

def signature_facade_to_bytes :
    (Arch : CArchSig) → (Endian : CEndianSig) → (R : SeparationLogicSig) →
    (D : DerivedPredSig Arch Endian R) → (S : StoreLibSig Arch Endian R D) →
    (self : ArrayFacade Arch Endian R D S) →
    (∀ p, R.derivable1 (self.undef_cell p)
      ((UCharArray Arch Endian R D S).undef_full p self.sizeA)) →
    (p : addr) → (n : Int) → 0 ≤ n →
    R.derivable1 (self.undef_full p n)
      ((UCharArray Arch Endian R D S).undef_full p (n * self.sizeA)) :=
  @ArrayFacade.undef_full_to_uchar_full

def signature_facade_bytes_to_full :
    (Arch : CArchSig) → (Endian : CEndianSig) → (R : SeparationLogicSig) →
    (D : DerivedPredSig Arch Endian R) → (S : StoreLibSig Arch Endian R D) →
    (self : ArrayFacade Arch Endian R D S) → (alignA : Int) →
    0 < alignA → Z.modulo self.sizeA alignA = 0 →
    (∀ p, Arch.aligned alignA p → R.derivable1
      ((UCharArray Arch Endian R D S).undef_full p self.sizeA) (self.undef_cell p)) →
    (p : addr) → (n : Int) → 0 ≤ n → Arch.aligned alignA p →
    R.derivable1 ((UCharArray Arch Endian R D S).undef_full p (n * self.sizeA))
      (self.undef_full p n) := @ArrayFacade.uchar_full_to_undef_full

section NonDefaultArchitecture

variable (Endian : CEndianSig) (R : SeparationLogicSig)
variable (D : DerivedPredSig Arch64 Endian R) (S : StoreLibSig Arch64 Endian R D)
variable (EC : ELEMENT_CELL Arch64 Endian R D S)

-- These calls cannot accidentally specialize the generic bridge to Arch32.
theorem singleton64 (p : addr) :
    R.logic_equiv ((⟨EC⟩ : ArrayFacade Arch64 Endian R D S).undef_full p 1)
      (EC.undef_cell p) := undef_full_one Arch64 Endian R D S EC p

theorem to_bytes_zero64
    (Helem : ∀ p, R.derivable1 (EC.undef_cell p)
      ((UCharArray Arch64 Endian R D S).undef_full p EC.sizeA)) (p : addr) :
    R.derivable1 ((⟨EC⟩ : ArrayFacade Arch64 Endian R D S).undef_full p 0)
      ((UCharArray Arch64 Endian R D S).undef_full p 0) := by
  simpa only [Int.zero_mul] using
    undef_full_to_uchar_full Arch64 Endian R D S EC Helem p 0 (by omega)

theorem from_bytes_zero64 (alignA : Int)
    (Halign : 0 < alignA) (Hstride : Z.modulo EC.sizeA alignA = 0)
    (Helem : ∀ p, Arch64.aligned alignA p → R.derivable1
      ((UCharArray Arch64 Endian R D S).undef_full p EC.sizeA) (EC.undef_cell p))
    (p : addr) (Hp : Arch64.aligned alignA p) :
    R.derivable1 ((UCharArray Arch64 Endian R D S).undef_full p 0)
      ((⟨EC⟩ : ArrayFacade Arch64 Endian R D S).undef_full p 0) := by
  simpa only [Int.zero_mul] using uchar_full_to_undef_full
    Arch64 Endian R D S EC alignA Halign Hstride Helem p 0 (by omega) Hp

-- Actual two-cell bridge calls use the existing proved UChar singleton
-- conversions; the facade supplies Arch64 and all other context parameters.
theorem uchar_to_bytes_two64 (p : addr) :
    R.derivable1 ((UCharArray Arch64 Endian R D S).undef_full p 2)
      ((UCharArray Arch64 Endian R D S).undef_full p 2) := by
  have h := (UCharArray Arch64 Endian R D S).undef_full_to_uchar_full
    (fun q => union_undef_uchar_to_uchar_full Arch64 Endian R D S q) p 2 (by decide)
  simpa only [show (UCharArray Arch64 Endian R D S).sizeA = 1 from rfl,
    Int.mul_one] using h

theorem bytes_to_uchar_two64 (p : addr) :
    R.derivable1 ((UCharArray Arch64 Endian R D S).undef_full p 2)
      ((UCharArray Arch64 Endian R D S).undef_full p 2) := by
  have hp : Arch64.aligned 1 p := by
    change Z.modulo p 1 = 0
    exact Int.fmod_one p
  have h := (UCharArray Arch64 Endian R D S).uchar_full_to_undef_full
    1 (by decide) (by change Z.modulo 1 1 = 0; decide)
    (fun q _ => union_uchar_full_to_undef_uchar Arch64 Endian R D S q)
    p 2 (by decide) hp
  simpa only [show (UCharArray Arch64 Endian R D S).sizeA = 1 from rfl,
    Int.mul_one] using h

end NonDefaultArchitecture

end ArrayUndefByteBridgeTests

-- Audit every declaration in the new production namespace, including generated
-- and private auxiliaries, plus the entire test namespace. No source axioms or
-- sorryAx may hide behind a theorem wrapper or an unlisted helper.
run_cmd do
  let sourceNames := #[
    ``undef_full_one, ``undef_full_nat_to_uchar_full,
    ``uchar_full_to_undef_full_nat, ``undef_full_to_uchar_full,
    ``uchar_full_to_undef_full,
    ``ArrayFacade.undef_full_one, ``ArrayFacade.undef_full_nat_to_uchar_full,
    ``ArrayFacade.uchar_full_to_undef_full_nat, ``ArrayFacade.undef_full_to_uchar_full,
    ``ArrayFacade.uchar_full_to_undef_full]
  let signatureNames := #[
    ``ArrayUndefByteBridgeTests.signature_one,
    ``ArrayUndefByteBridgeTests.signature_nat_to_bytes,
    ``ArrayUndefByteBridgeTests.signature_bytes_to_nat,
    ``ArrayUndefByteBridgeTests.signature_to_bytes,
    ``ArrayUndefByteBridgeTests.signature_bytes_to_full,
    ``ArrayUndefByteBridgeTests.signature_facade_one,
    ``ArrayUndefByteBridgeTests.signature_facade_nat_to_bytes,
    ``ArrayUndefByteBridgeTests.signature_facade_bytes_to_nat,
    ``ArrayUndefByteBridgeTests.signature_facade_to_bytes,
    ``ArrayUndefByteBridgeTests.signature_facade_bytes_to_full]
  let behaviorNames := #[
    ``ArrayUndefByteBridgeTests.singleton64,
    ``ArrayUndefByteBridgeTests.to_bytes_zero64,
    ``ArrayUndefByteBridgeTests.from_bytes_zero64,
    ``ArrayUndefByteBridgeTests.uchar_to_bytes_two64,
    ``ArrayUndefByteBridgeTests.bytes_to_uchar_two64]
  let env ← getEnv
  for name in sourceNames do
    match env.find? name with
    | some (.defnInfo _) => pure ()
    | some (.thmInfo _) => pure ()
    | some _ => throwError "undefined-array byte bridge is not a definition/theorem: {name}"
    | none => throwError "missing undefined-array byte bridge: {name}"
  for name in signatureNames do
    match env.find? name with
    | some (.defnInfo _) => pure ()
    | some _ => throwError "undefined-array bridge signature is not a definition: {name}"
    | none => throwError "missing undefined-array bridge signature: {name}"
  for name in behaviorNames do
    match env.find? name with
    | some (.thmInfo _) => pure ()
    | some _ => throwError "undefined-array bridge behavior is not a theorem: {name}"
    | none => throwError "missing undefined-array bridge behavior: {name}"
  let mut sourceCount := 0
  let mut testCount := 0
  for (name, info) in env.constants.toList do
    let publicName := privateToUserName name
    let sourceRelevant :=
      (`SimpleC.SL.ArrayLib.ArrayLibSig.ArrayUndefByteBridge).isPrefixOf publicName ||
      sourceNames.any (fun source => source.isPrefixOf publicName)
    let testRelevant := (`ArrayUndefByteBridgeTests).isPrefixOf publicName
    if sourceRelevant || testRelevant then
      if sourceRelevant then sourceCount := sourceCount + 1
      if testRelevant then testCount := testCount + 1
      match info with
      | .axiomInfo _ => throwError "undefined-array byte-bridge source/test axiom: {name}"
      | _ => pure ()
      for ax in (← collectAxioms name) do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} depends on unexpected axiom {ax}"
  unless sourceCount ≥ 10 && testCount ≥ 15 do
    throwError "incomplete undefined-array bridge audit: source={sourceCount}, test={testCount}"
  logInfo m!"Undefined-array byte bridges: 10 complete source/facade signatures; {sourceCount} source and {testCount} test/private declarations audited without new axioms or sorryAx"
