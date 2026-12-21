import SimpleC.SL.ArrayByteBridge
import Lean.PrivateName
import Lean.Util.CollectAxioms

open AUXLib
open SimpleC.SL.ArrayLib
open SimpleC.SL.ArrayLib.ArrayLibSig
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CArch
open SimpleC.SL.Mem
open SimpleC.SL.StoreAux
open Unifysl.LogicGenerator.demo932
open Lean Elab Command

namespace ArrayByteBridgeTests

-- Full @ types fix the complete binder list. In particular no CEnv, cell
-- instance or shift hypothesis may be silently captured by these bridges.
noncomputable def signature_chunks :
    (Arch : CArchSig) → (Endian : CEndianSig) → (R : SeparationLogicSig) →
    (D : DerivedPredSig Arch Endian R) → (S : StoreLibSig Arch Endian R D) →
    addr → List Int → R.expr := @union_uchar_chunks

def signature_chunks_size : List Int → Int := @union_uchar_chunks_size

def signature_size_nonnegative :
    (sizes : List Int) → Forall (fun n => 0 ≤ n) sizes →
    0 ≤ union_uchar_chunks_size sizes := @union_uchar_chunks_size_nonnegative

def signature_chunks_to_full :
    (Arch : CArchSig) → (Endian : CEndianSig) → (R : SeparationLogicSig) →
    (D : DerivedPredSig Arch Endian R) → (S : StoreLibSig Arch Endian R D) →
    (p : addr) → (sizes : List Int) → Forall (fun n => 0 ≤ n) sizes →
    R.derivable1 (union_uchar_chunks Arch Endian R D S p sizes)
      ((UCharArray Arch Endian R D S).undef_full p (union_uchar_chunks_size sizes)) :=
  @union_uchar_chunks_to_full

def signature_full_to_chunks :
    (Arch : CArchSig) → (Endian : CEndianSig) → (R : SeparationLogicSig) →
    (D : DerivedPredSig Arch Endian R) → (S : StoreLibSig Arch Endian R D) →
    (p : addr) → (sizes : List Int) → Forall (fun n => 0 ≤ n) sizes →
    R.derivable1
      ((UCharArray Arch Endian R D S).undef_full p (union_uchar_chunks_size sizes))
      (union_uchar_chunks Arch Endian R D S p sizes) :=
  @union_uchar_full_to_chunks

def signature_aligned_weaken :
    (Arch : CArchSig) → (whole part p : Int) →
    0 < whole → 0 < part → Z.modulo whole part = 0 →
    Arch.aligned whole p → Arch.aligned part p := @union_aligned_weaken

def signature_aligned_add_stride :
    (Arch : CArchSig) → (a p stride : Int) →
    0 < a → Arch.aligned a p → Z.modulo stride a = 0 →
    Arch.aligned a (p + stride) := @union_aligned_add_stride

def signature_undef_char_to_full :
    (Arch : CArchSig) → (Endian : CEndianSig) → (R : SeparationLogicSig) →
    (D : DerivedPredSig Arch Endian R) → (S : StoreLibSig Arch Endian R D) →
    (p : addr) → R.derivable1 (undef_store_char Arch R p)
      ((UCharArray Arch Endian R D S).undef_full p 1) :=
  @union_undef_char_to_uchar_full

def signature_full_to_undef_char :
    (Arch : CArchSig) → (Endian : CEndianSig) → (R : SeparationLogicSig) →
    (D : DerivedPredSig Arch Endian R) → (S : StoreLibSig Arch Endian R D) →
    (p : addr) → R.derivable1 ((UCharArray Arch Endian R D S).undef_full p 1)
      (undef_store_char Arch R p) :=
  @union_uchar_full_to_undef_char

def signature_undef_uchar_to_full :
    (Arch : CArchSig) → (Endian : CEndianSig) → (R : SeparationLogicSig) →
    (D : DerivedPredSig Arch Endian R) → (S : StoreLibSig Arch Endian R D) →
    (p : addr) → R.derivable1 (undef_store_uchar Arch R p)
      ((UCharArray Arch Endian R D S).undef_full p 1) :=
  @union_undef_uchar_to_uchar_full

def signature_full_to_undef_uchar :
    (Arch : CArchSig) → (Endian : CEndianSig) → (R : SeparationLogicSig) →
    (D : DerivedPredSig Arch Endian R) → (S : StoreLibSig Arch Endian R D) →
    (p : addr) → R.derivable1 ((UCharArray Arch Endian R D S).undef_full p 1)
      (undef_store_uchar Arch R p) :=
  @union_uchar_full_to_undef_uchar

def signature_undef_bool_to_full :
    (Arch : CArchSig) → (Endian : CEndianSig) → (R : SeparationLogicSig) →
    (D : DerivedPredSig Arch Endian R) → (S : StoreLibSig Arch Endian R D) →
    (p : addr) → R.derivable1 (undef_store_bool Arch R p)
      ((UCharArray Arch Endian R D S).undef_full p 1) :=
  @union_undef_bool_to_uchar_full

def signature_full_to_undef_bool :
    (Arch : CArchSig) → (Endian : CEndianSig) → (R : SeparationLogicSig) →
    (D : DerivedPredSig Arch Endian R) → (S : StoreLibSig Arch Endian R D) →
    (p : addr) → R.derivable1 ((UCharArray Arch Endian R D S).undef_full p 1)
      (undef_store_bool Arch R p) :=
  @union_uchar_full_to_undef_bool

section Equations

variable (Arch : CArchSig) (Endian : CEndianSig) (R : SeparationLogicSig)
variable (D : DerivedPredSig Arch Endian R) (S : StoreLibSig Arch Endian R D)

theorem chunks_nil (p : addr) :
    union_uchar_chunks Arch Endian R D S p [] = R.emp := rfl

theorem chunks_cons (p n : Int) (rest : List Int) :
    union_uchar_chunks Arch Endian R D S p (n :: rest) =
      R.sepcon ((UCharArray Arch Endian R D S).undef_full p n)
        (union_uchar_chunks Arch Endian R D S (p + n) rest) := rfl

-- These are complete address-to-assertion functions, not equalities at a
-- selected address or any claim about initialized Char/Bool values.
theorem undef_char_eq_uchar :
    undef_store_char Arch R = undef_store_uchar Arch R := rfl

theorem undef_char_eq_bool :
    undef_store_char Arch R = undef_store_bool Arch R := by
  funext p state
  apply propext
  constructor
  · intro h
    exact ⟨h.1, R.toContext.derivable1_sepcon_emp_l _ state h.2⟩
  · intro h
    exact ⟨h.1, R.toContext.derivable1_sepcon_emp_r _ state h.2⟩

theorem undef_uchar_eq_bool :
    undef_store_uchar Arch R = undef_store_bool Arch R := undef_char_eq_bool Arch R

include Endian D S in
theorem char_undef_byte_roundtrip (p : addr) :
    R.derivable1 (undef_store_char Arch R p) (undef_store_char Arch R p) :=
  R.toContext.derivable1_trans _ _ _
    (union_undef_char_to_uchar_full Arch Endian R D S p)
    (union_uchar_full_to_undef_char Arch Endian R D S p)

include Endian D S in
theorem bool_undef_byte_roundtrip (p : addr) :
    R.derivable1 (undef_store_bool Arch R p) (undef_store_bool Arch R p) :=
  R.toContext.derivable1_trans _ _ _
    (union_undef_bool_to_uchar_full Arch Endian R D S p)
    (union_uchar_full_to_undef_bool Arch Endian R D S p)

end Equations

theorem size_nil : union_uchar_chunks_size [] = 0 := rfl

theorem size_all_zero : union_uchar_chunks_size [0, 0, 0] = 0 := rfl

-- Sum zero alone is not the chunks lemma's nonnegative-block hypothesis.
theorem negative_blocks_sum_zero : union_uchar_chunks_size [-1, 1] = 0 := rfl

theorem negative_blocks_not_nonnegative :
    ¬ Forall (fun n : Int => 0 ≤ n) [-1, 1] := by
  intro h
  have hnegative : (0 : Int) ≤ -1 := h.mem (by simp)
  omega

section NondefaultArchitecture

variable (Endian : CEndianSig) (R : SeparationLogicSig)
variable (D : DerivedPredSig Arch64 Endian R) (S : StoreLibSig Arch64 Endian R D)

private theorem zero_blocks_nonnegative :
    Forall (fun n : Int => 0 ≤ n) [0, 0, 0] :=
  .cons (by decide) (.cons (by decide) (.cons (by decide) .nil))

private theorem mixed_blocks_nonnegative :
    Forall (fun n : Int => 0 ≤ n) [0, 2, 3] :=
  .cons (by decide) (.cons (by decide) (.cons (by decide) .nil))

theorem arch64_zero_chunks_equiv_emp (p : addr) :
    R.logic_equiv (union_uchar_chunks Arch64 Endian R D S p [0, 0, 0]) R.emp := by
  constructor
  · exact R.toContext.derivable1_trans _ _ _
      (union_uchar_chunks_to_full Arch64 Endian R D S p [0, 0, 0]
        zero_blocks_nonnegative)
      ((UCharArray Arch64 Endian R D S).undef_full_empty p).left
  · exact R.toContext.derivable1_trans _ _ _
      ((UCharArray Arch64 Endian R D S).undef_full_empty p).right
      (union_uchar_full_to_chunks Arch64 Endian R D S p [0, 0, 0]
        zero_blocks_nonnegative)

theorem arch64_chunks_to_full (p : addr) :
    R.derivable1 (union_uchar_chunks Arch64 Endian R D S p [0, 2, 3])
      ((UCharArray Arch64 Endian R D S).undef_full p 5) :=
  union_uchar_chunks_to_full Arch64 Endian R D S p [0, 2, 3]
    mixed_blocks_nonnegative

theorem arch64_full_to_chunks (p : addr) :
    R.derivable1 ((UCharArray Arch64 Endian R D S).undef_full p 5)
      (union_uchar_chunks Arch64 Endian R D S p [0, 2, 3]) :=
  union_uchar_full_to_chunks Arch64 Endian R D S p [0, 2, 3]
    mixed_blocks_nonnegative

theorem arch64_weaken : Arch64.aligned 4 24 :=
  union_aligned_weaken Arch64 8 4 24 (by decide) (by decide) (by decide)
    (by unfold CArchSig.aligned Z.modulo; decide)

theorem arch64_negative_stride : Arch64.aligned 8 (-8) := by
  have h := union_aligned_add_stride Arch64 8 8 (-16) (by decide)
    (by unfold CArchSig.aligned Z.modulo; decide) (by decide)
  simpa only [show (8 : Int) + (-16) = -8 by omega] using h

end NondefaultArchitecture

-- This inhabited assertion model is a test fixture, not a production memory
-- model. It distinguishes an empty byte array from impossible negative chunks.
private def testRules : SeparationLogicSig where
  toContext := Facade.Smoke.Ctx
  mstore := fun _ _ _ => False
  mstore_noninit := fun _ _ => False
  mstore_mstore_noninit := by
    intro _ _ _ h
    exact False.elim h
  mstore_eqm := by
    intro _ _ _ _ _ h
    exact False.elim h
  dup_mstore_noninit := by
    intro _ _ h
    rcases h with ⟨_, _, _, hFalse, _⟩
    exact False.elim hFalse

theorem negative_chunks_cannot_replace_empty_full
    (Endian : CEndianSig) (D : DerivedPredSig Arch64 Endian testRules)
    (S : StoreLibSig Arch64 Endian testRules D) (p : addr) :
    ¬ testRules.derivable1
      ((UCharArray Arch64 Endian testRules D S).undef_full p 0)
      (union_uchar_chunks Arch64 Endian testRules D S p [-1, 1]) := by
  intro h
  have hzero : (UCharArray Arch64 Endian testRules D S).undef_full p 0 PUnit.unit :=
    ⟨rfl, True.intro⟩
  have hchunks := h PUnit.unit hzero
  rcases hchunks with ⟨_, _, _, hnegative, _⟩
  have hbad : (0 : Int) = -1 := hnegative.1
  omega

end ArrayByteBridgeTests

-- Thirteen production roots (including equation/recursor auxiliaries), plus all
-- public/private test declarations, have only the three foundational axioms.
run_cmd do
  let sourceNames := #[
    ``union_uchar_chunks, ``union_uchar_chunks_size,
    ``union_uchar_chunks_size_nonnegative, ``union_uchar_chunks_to_full,
    ``union_uchar_full_to_chunks, ``union_aligned_weaken, ``union_aligned_add_stride,
    ``union_undef_char_to_uchar_full, ``union_uchar_full_to_undef_char,
    ``union_undef_uchar_to_uchar_full, ``union_uchar_full_to_undef_uchar,
    ``union_undef_bool_to_uchar_full, ``union_uchar_full_to_undef_bool]
  let signatureNames := #[
    ``ArrayByteBridgeTests.signature_chunks,
    ``ArrayByteBridgeTests.signature_chunks_size,
    ``ArrayByteBridgeTests.signature_size_nonnegative,
    ``ArrayByteBridgeTests.signature_chunks_to_full,
    ``ArrayByteBridgeTests.signature_full_to_chunks,
    ``ArrayByteBridgeTests.signature_aligned_weaken,
    ``ArrayByteBridgeTests.signature_aligned_add_stride,
    ``ArrayByteBridgeTests.signature_undef_char_to_full,
    ``ArrayByteBridgeTests.signature_full_to_undef_char,
    ``ArrayByteBridgeTests.signature_undef_uchar_to_full,
    ``ArrayByteBridgeTests.signature_full_to_undef_uchar,
    ``ArrayByteBridgeTests.signature_undef_bool_to_full,
    ``ArrayByteBridgeTests.signature_full_to_undef_bool]
  let env ← getEnv
  unless signatureNames.size = 13 && signatureNames.toList.eraseDups.length = 13 do
    throwError "byte-bridge signature manifest must contain 13 distinct signatures"
  for name in signatureNames do
    match env.find? name with
    | some (.defnInfo _) => pure ()
    | some (.thmInfo _) => pure ()
    | some _ => throwError "byte-bridge signature is not a definition/theorem: {name}"
    | none => throwError "missing byte-bridge complete signature: {name}"
  for name in sourceNames do
    unless env.contains name do
      throwError "missing byte-bridge source declaration: {name}"
  let mut sourceCount := 0
  let mut testCount := 0
  for (name, info) in env.constants.toList do
    let text := name.toString
    let publicName := privateToUserName name
    let sourceRelevant := sourceNames.any fun source => source.isPrefixOf publicName
    let testRelevant := text.startsWith "ArrayByteBridgeTests." ||
      text.startsWith "_private.ArrayByteBridgeTests."
    if sourceRelevant || testRelevant then
      if sourceRelevant then sourceCount := sourceCount + 1
      if testRelevant then testCount := testCount + 1
      match info with
      | .axiomInfo _ => throwError "byte-bridge source/test axiom: {name}"
      | _ => pure ()
      for ax in (← collectAxioms name) do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} depends on unexpected axiom {ax}"
  unless sourceCount ≥ 13 && testCount ≥ 13 do
    throwError "incomplete byte-bridge audit coverage: source={sourceCount}, test={testCount}"
  logInfo m!"Byte bridges: 13 complete signatures and 13 source roots; {sourceCount} source and {testCount} test/private declarations audited without source axioms or sorryAx"
