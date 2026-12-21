import SimpleC.SL.ScalarByteBridge
import Lean.PrivateName
import Lean.Util.CollectAxioms

open SimpleC.SL.ArrayLib.ArrayLibSig
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CArch
open SimpleC.SL.Mem
open SimpleC.SL.StoreAux
open Lean Elab Command

namespace ScalarByteBridgeTests

theorem signature_integer_to_bytes :
    (Arch : CArchSig) → (Endian : CEndianSig) → (R : SeparationLogicSig) →
    (D : DerivedPredSig Arch Endian R) → (S : StoreLibSig Arch Endian R D) →
    (n : Nat) → (align p : Int) →
    R.derivable1 (undef_store_integer Arch R n align p)
      ((UCharArray Arch Endian R D S).undef_full p (Int.ofNat n)) :=
  @union_undef_integer_to_uchar_full

theorem signature_bytes_to_integer :
    (Arch : CArchSig) → (Endian : CEndianSig) → (R : SeparationLogicSig) →
    (D : DerivedPredSig Arch Endian R) → (S : StoreLibSig Arch Endian R D) →
    (n : Nat) → (align p : Int) → 0 < n → Arch.aligned align p →
    R.derivable1 ((UCharArray Arch Endian R D S).undef_full p (Int.ofNat n))
      (undef_store_integer Arch R n align p) :=
  @union_uchar_full_to_undef_integer

theorem signature_bytes_to_indexed :
    (Arch : CArchSig) → (Endian : CEndianSig) → (R : SeparationLogicSig) →
    (D : DerivedPredSig Arch Endian R) → (S : StoreLibSig Arch Endian R D) →
    (n : Nat) → (x lo : Int) → Arch.valid_addr_range (x + lo) (Int.ofNat n) →
    R.derivable1 (undef_store_bytes R (x + lo) n)
      (indexed_undef_seg R ((UCharArray Arch Endian R D S).undef_at x)
        lo (lo + Int.ofNat n) n) :=
  @union_bytes_to_indexed_uchar

theorem signature_indexed_to_bytes :
    (Arch : CArchSig) → (Endian : CEndianSig) → (R : SeparationLogicSig) →
    (D : DerivedPredSig Arch Endian R) → (S : StoreLibSig Arch Endian R D) →
    (n : Nat) → (x lo : Int) →
    R.derivable1
      (indexed_undef_seg R ((UCharArray Arch Endian R D S).undef_at x)
        lo (lo + Int.ofNat n) n)
      (R.andp (R.coq_prop (n = 0 ∨ Arch.valid_addr_range (x + lo) (Int.ofNat n)))
        (undef_store_bytes R (x + lo) n)) :=
  @union_indexed_uchar_to_bytes

-- Exact complete signatures: no CEnv, no fixed default architecture, and no
-- dropped reverse alignment hypothesis. Undefined bytes never restore a value.
theorem signature_short_to_bytes :
    (Arch : CArchSig) → (Endian : CEndianSig) → (R : SeparationLogicSig) →
    (D : DerivedPredSig Arch Endian R) → (S : StoreLibSig Arch Endian R D) →
    (p : addr) → R.derivable1 (undef_store_short Arch R p)
      ((UCharArray Arch Endian R D S).undef_full p 2) :=
  @union_undef_short_to_uchar_full

theorem signature_bytes_to_short :
    (Arch : CArchSig) → (Endian : CEndianSig) → (R : SeparationLogicSig) →
    (D : DerivedPredSig Arch Endian R) → (S : StoreLibSig Arch Endian R D) →
    (p : addr) → Arch.aligned 2 p →
    R.derivable1 ((UCharArray Arch Endian R D S).undef_full p 2)
      (undef_store_short Arch R p) :=
  @union_uchar_full_to_undef_short

theorem signature_ushort_to_bytes :
    (Arch : CArchSig) → (Endian : CEndianSig) → (R : SeparationLogicSig) →
    (D : DerivedPredSig Arch Endian R) → (S : StoreLibSig Arch Endian R D) →
    (p : addr) → R.derivable1 (undef_store_ushort Arch R p)
      ((UCharArray Arch Endian R D S).undef_full p 2) :=
  @union_undef_ushort_to_uchar_full

theorem signature_bytes_to_ushort :
    (Arch : CArchSig) → (Endian : CEndianSig) → (R : SeparationLogicSig) →
    (D : DerivedPredSig Arch Endian R) → (S : StoreLibSig Arch Endian R D) →
    (p : addr) → Arch.aligned 2 p →
    R.derivable1 ((UCharArray Arch Endian R D S).undef_full p 2)
      (undef_store_ushort Arch R p) :=
  @union_uchar_full_to_undef_ushort

theorem signature_int_to_bytes :
    (Arch : CArchSig) → (Endian : CEndianSig) → (R : SeparationLogicSig) →
    (D : DerivedPredSig Arch Endian R) → (S : StoreLibSig Arch Endian R D) →
    (p : addr) → R.derivable1 (undef_store_int Arch R p)
      ((UCharArray Arch Endian R D S).undef_full p 4) :=
  @union_undef_int_to_uchar_full

theorem signature_bytes_to_int :
    (Arch : CArchSig) → (Endian : CEndianSig) → (R : SeparationLogicSig) →
    (D : DerivedPredSig Arch Endian R) → (S : StoreLibSig Arch Endian R D) →
    (p : addr) → Arch.aligned 4 p →
    R.derivable1 ((UCharArray Arch Endian R D S).undef_full p 4)
      (undef_store_int Arch R p) :=
  @union_uchar_full_to_undef_int

theorem signature_uint_to_bytes :
    (Arch : CArchSig) → (Endian : CEndianSig) → (R : SeparationLogicSig) →
    (D : DerivedPredSig Arch Endian R) → (S : StoreLibSig Arch Endian R D) →
    (p : addr) → R.derivable1 (undef_store_uint Arch R p)
      ((UCharArray Arch Endian R D S).undef_full p 4) :=
  @union_undef_uint_to_uchar_full

theorem signature_bytes_to_uint :
    (Arch : CArchSig) → (Endian : CEndianSig) → (R : SeparationLogicSig) →
    (D : DerivedPredSig Arch Endian R) → (S : StoreLibSig Arch Endian R D) →
    (p : addr) → Arch.aligned 4 p →
    R.derivable1 ((UCharArray Arch Endian R D S).undef_full p 4)
      (undef_store_uint Arch R p) :=
  @union_uchar_full_to_undef_uint

theorem signature_float_to_bytes :
    (Arch : CArchSig) → (Endian : CEndianSig) → (R : SeparationLogicSig) →
    (D : DerivedPredSig Arch Endian R) → (S : StoreLibSig Arch Endian R D) →
    (p : addr) → R.derivable1 (undef_store_float Arch R p)
      ((UCharArray Arch Endian R D S).undef_full p 4) :=
  @union_undef_float_to_uchar_full

theorem signature_bytes_to_float :
    (Arch : CArchSig) → (Endian : CEndianSig) → (R : SeparationLogicSig) →
    (D : DerivedPredSig Arch Endian R) → (S : StoreLibSig Arch Endian R D) →
    (p : addr) → Arch.aligned 4 p →
    R.derivable1 ((UCharArray Arch Endian R D S).undef_full p 4)
      (undef_store_float Arch R p) :=
  @union_uchar_full_to_undef_float

theorem signature_int64_to_bytes :
    (Arch : CArchSig) → (Endian : CEndianSig) → (R : SeparationLogicSig) →
    (D : DerivedPredSig Arch Endian R) → (S : StoreLibSig Arch Endian R D) →
    (p : addr) → R.derivable1 (undef_store_int64 Arch R p)
      ((UCharArray Arch Endian R D S).undef_full p 8) :=
  @union_undef_int64_to_uchar_full

theorem signature_bytes_to_int64 :
    (Arch : CArchSig) → (Endian : CEndianSig) → (R : SeparationLogicSig) →
    (D : DerivedPredSig Arch Endian R) → (S : StoreLibSig Arch Endian R D) →
    (p : addr) → Arch.aligned 8 p →
    R.derivable1 ((UCharArray Arch Endian R D S).undef_full p 8)
      (undef_store_int64 Arch R p) :=
  @union_uchar_full_to_undef_int64

theorem signature_uint64_to_bytes :
    (Arch : CArchSig) → (Endian : CEndianSig) → (R : SeparationLogicSig) →
    (D : DerivedPredSig Arch Endian R) → (S : StoreLibSig Arch Endian R D) →
    (p : addr) → R.derivable1 (undef_store_uint64 Arch R p)
      ((UCharArray Arch Endian R D S).undef_full p 8) :=
  @union_undef_uint64_to_uchar_full

theorem signature_bytes_to_uint64 :
    (Arch : CArchSig) → (Endian : CEndianSig) → (R : SeparationLogicSig) →
    (D : DerivedPredSig Arch Endian R) → (S : StoreLibSig Arch Endian R D) →
    (p : addr) → Arch.aligned 8 p →
    R.derivable1 ((UCharArray Arch Endian R D S).undef_full p 8)
      (undef_store_uint64 Arch R p) :=
  @union_uchar_full_to_undef_uint64

theorem signature_double_to_bytes :
    (Arch : CArchSig) → (Endian : CEndianSig) → (R : SeparationLogicSig) →
    (D : DerivedPredSig Arch Endian R) → (S : StoreLibSig Arch Endian R D) →
    (p : addr) → R.derivable1 (undef_store_double Arch R p)
      ((UCharArray Arch Endian R D S).undef_full p 8) :=
  @union_undef_double_to_uchar_full

theorem signature_bytes_to_double :
    (Arch : CArchSig) → (Endian : CEndianSig) → (R : SeparationLogicSig) →
    (D : DerivedPredSig Arch Endian R) → (S : StoreLibSig Arch Endian R D) →
    (p : addr) → Arch.aligned 8 p →
    R.derivable1 ((UCharArray Arch Endian R D S).undef_full p 8)
      (undef_store_double Arch R p) :=
  @union_uchar_full_to_undef_double

theorem signature_ptr_to_bytes :
    (Arch : CArchSig) → (Endian : CEndianSig) → (R : SeparationLogicSig) →
    (D : DerivedPredSig Arch Endian R) → (S : StoreLibSig Arch Endian R D) →
    (p : addr) → R.derivable1 (undef_store_ptr Arch R p)
      ((UCharArray Arch Endian R D S).undef_full p Arch.ptr_size_Z) :=
  @union_undef_ptr_to_uchar_full

theorem signature_bytes_to_ptr :
    (Arch : CArchSig) → (Endian : CEndianSig) → (R : SeparationLogicSig) →
    (D : DerivedPredSig Arch Endian R) → (S : StoreLibSig Arch Endian R D) →
    (p : addr) → Arch.aligned Arch.ptr_align p →
    R.derivable1 ((UCharArray Arch Endian R D S).undef_full p Arch.ptr_size_Z)
      (undef_store_ptr Arch R p) :=
  @union_uchar_full_to_undef_ptr

theorem signature_int128_to_bytes :
    (Arch : CArchSig) → (Endian : CEndianSig) → (R : SeparationLogicSig) →
    (D : DerivedPredSig Arch Endian R) → (S : StoreLibSig Arch Endian R D) →
    (p : addr) → R.derivable1 (undef_store_int128 Arch R p)
      ((UCharArray Arch Endian R D S).undef_full p 16) :=
  @union_undef_int128_to_uchar_full

theorem signature_bytes_to_int128 :
    (Arch : CArchSig) → (Endian : CEndianSig) → (R : SeparationLogicSig) →
    (D : DerivedPredSig Arch Endian R) → (S : StoreLibSig Arch Endian R D) →
    (p : addr) → Arch.aligned 16 p →
    R.derivable1 ((UCharArray Arch Endian R D S).undef_full p 16)
      (undef_store_int128 Arch R p) :=
  @union_uchar_full_to_undef_int128

theorem signature_uint128_to_bytes :
    (Arch : CArchSig) → (Endian : CEndianSig) → (R : SeparationLogicSig) →
    (D : DerivedPredSig Arch Endian R) → (S : StoreLibSig Arch Endian R D) →
    (p : addr) → R.derivable1 (undef_store_uint128 Arch R p)
      ((UCharArray Arch Endian R D S).undef_full p 16) :=
  @union_undef_uint128_to_uchar_full

theorem signature_bytes_to_uint128 :
    (Arch : CArchSig) → (Endian : CEndianSig) → (R : SeparationLogicSig) →
    (D : DerivedPredSig Arch Endian R) → (S : StoreLibSig Arch Endian R D) →
    (p : addr) → Arch.aligned 16 p →
    R.derivable1 ((UCharArray Arch Endian R D S).undef_full p 16)
      (undef_store_uint128 Arch R p) :=
  @union_uchar_full_to_undef_uint128

theorem signature_long_double_to_bytes :
    (Arch : CArchSig) → (Endian : CEndianSig) → (R : SeparationLogicSig) →
    (D : DerivedPredSig Arch Endian R) → (S : StoreLibSig Arch Endian R D) →
    (p : addr) → R.derivable1 (undef_store_long_double Arch R p)
      ((UCharArray Arch Endian R D S).undef_full p 16) :=
  @union_undef_long_double_to_uchar_full

theorem signature_bytes_to_long_double :
    (Arch : CArchSig) → (Endian : CEndianSig) → (R : SeparationLogicSig) →
    (D : DerivedPredSig Arch Endian R) → (S : StoreLibSig Arch Endian R D) →
    (p : addr) → Arch.aligned 16 p →
    R.derivable1 ((UCharArray Arch Endian R D S).undef_full p 16)
      (undef_store_long_double Arch R p) :=
  @union_uchar_full_to_undef_long_double

section Roundtrips

variable (Arch : CArchSig) (Endian : CEndianSig) (R : SeparationLogicSig)
variable (D : DerivedPredSig Arch Endian R) (S : StoreLibSig Arch Endian R D)

include Endian D S in
theorem int64_undefined_roundtrip (p : addr) (hp : Arch.aligned 8 p) :
    R.derivable1 (undef_store_int64 Arch R p) (undef_store_int64 Arch R p) :=
  R.toContext.derivable1_trans _ _ _
    (union_undef_int64_to_uchar_full Arch Endian R D S p)
    (union_uchar_full_to_undef_int64 Arch Endian R D S p hp)

include Endian D S in
theorem long_double_undefined_roundtrip (p : addr) (hp : Arch.aligned 16 p) :
    R.derivable1 (undef_store_long_double Arch R p) (undef_store_long_double Arch R p) :=
  R.toContext.derivable1_trans _ _ _
    (union_undef_long_double_to_uchar_full Arch Endian R D S p)
    (union_uchar_full_to_undef_long_double Arch Endian R D S p hp)

end Roundtrips

section PointerArchitectures

variable (Endian : CEndianSig) (R : SeparationLogicSig)

theorem ptr32_to_four (D : DerivedPredSig Arch32 Endian R)
    (S : StoreLibSig Arch32 Endian R D) (p : addr) :
    R.derivable1 (undef_store_ptr Arch32 R p)
      ((UCharArray Arch32 Endian R D S).undef_full p 4) :=
  union_undef_ptr_to_uchar_full Arch32 Endian R D S p

theorem ptr64_to_eight (D : DerivedPredSig Arch64 Endian R)
    (S : StoreLibSig Arch64 Endian R D) (p : addr) :
    R.derivable1 (undef_store_ptr Arch64 R p)
      ((UCharArray Arch64 Endian R D S).undef_full p 8) :=
  union_undef_ptr_to_uchar_full Arch64 Endian R D S p

theorem four_to_ptr32 (D : DerivedPredSig Arch32 Endian R)
    (S : StoreLibSig Arch32 Endian R D) (p : addr) (hp : Arch32.aligned 4 p) :
    R.derivable1 ((UCharArray Arch32 Endian R D S).undef_full p 4)
      (undef_store_ptr Arch32 R p) :=
  union_uchar_full_to_undef_ptr Arch32 Endian R D S p hp

theorem eight_to_ptr64 (D : DerivedPredSig Arch64 Endian R)
    (S : StoreLibSig Arch64 Endian R D) (p : addr) (hp : Arch64.aligned 8 p) :
    R.derivable1 ((UCharArray Arch64 Endian R D S).undef_full p 8)
      (undef_store_ptr Arch64 R p) :=
  union_uchar_full_to_undef_ptr Arch64 Endian R D S p hp

end PointerArchitectures

end ScalarByteBridgeTests

-- Audit every public bridge, its generated auxiliaries, every private scalar_
-- proof/definition, and every public/private test. Only Lean's standard three
-- foundational axioms are permitted; source axioms and sorryAx are rejected.
run_cmd do
  let sourceNames := #[
    ``union_undef_integer_to_uchar_full,
    ``union_uchar_full_to_undef_integer,
    ``union_bytes_to_indexed_uchar,
    ``union_indexed_uchar_to_bytes,
    ``union_undef_short_to_uchar_full,
    ``union_uchar_full_to_undef_short,
    ``union_undef_ushort_to_uchar_full,
    ``union_uchar_full_to_undef_ushort,
    ``union_undef_int_to_uchar_full,
    ``union_uchar_full_to_undef_int,
    ``union_undef_uint_to_uchar_full,
    ``union_uchar_full_to_undef_uint,
    ``union_undef_float_to_uchar_full,
    ``union_uchar_full_to_undef_float,
    ``union_undef_int64_to_uchar_full,
    ``union_uchar_full_to_undef_int64,
    ``union_undef_uint64_to_uchar_full,
    ``union_uchar_full_to_undef_uint64,
    ``union_undef_double_to_uchar_full,
    ``union_uchar_full_to_undef_double,
    ``union_undef_ptr_to_uchar_full,
    ``union_uchar_full_to_undef_ptr,
    ``union_undef_int128_to_uchar_full,
    ``union_uchar_full_to_undef_int128,
    ``union_undef_uint128_to_uchar_full,
    ``union_uchar_full_to_undef_uint128,
    ``union_undef_long_double_to_uchar_full,
    ``union_uchar_full_to_undef_long_double]
  let signatureNames := #[
    ``ScalarByteBridgeTests.signature_integer_to_bytes,
    ``ScalarByteBridgeTests.signature_bytes_to_integer,
    ``ScalarByteBridgeTests.signature_bytes_to_indexed,
    ``ScalarByteBridgeTests.signature_indexed_to_bytes,
    ``ScalarByteBridgeTests.signature_short_to_bytes,
    ``ScalarByteBridgeTests.signature_bytes_to_short,
    ``ScalarByteBridgeTests.signature_ushort_to_bytes,
    ``ScalarByteBridgeTests.signature_bytes_to_ushort,
    ``ScalarByteBridgeTests.signature_int_to_bytes,
    ``ScalarByteBridgeTests.signature_bytes_to_int,
    ``ScalarByteBridgeTests.signature_uint_to_bytes,
    ``ScalarByteBridgeTests.signature_bytes_to_uint,
    ``ScalarByteBridgeTests.signature_float_to_bytes,
    ``ScalarByteBridgeTests.signature_bytes_to_float,
    ``ScalarByteBridgeTests.signature_int64_to_bytes,
    ``ScalarByteBridgeTests.signature_bytes_to_int64,
    ``ScalarByteBridgeTests.signature_uint64_to_bytes,
    ``ScalarByteBridgeTests.signature_bytes_to_uint64,
    ``ScalarByteBridgeTests.signature_double_to_bytes,
    ``ScalarByteBridgeTests.signature_bytes_to_double,
    ``ScalarByteBridgeTests.signature_ptr_to_bytes,
    ``ScalarByteBridgeTests.signature_bytes_to_ptr,
    ``ScalarByteBridgeTests.signature_int128_to_bytes,
    ``ScalarByteBridgeTests.signature_bytes_to_int128,
    ``ScalarByteBridgeTests.signature_uint128_to_bytes,
    ``ScalarByteBridgeTests.signature_bytes_to_uint128,
    ``ScalarByteBridgeTests.signature_long_double_to_bytes,
    ``ScalarByteBridgeTests.signature_bytes_to_long_double]
  let env ← getEnv
  unless signatureNames.size = 28 && signatureNames.toList.eraseDups.length = 28 do
    throwError "scalar-byte signature manifest must contain 28 distinct signatures"
  for name in signatureNames do
    match env.find? name with
    | some (.thmInfo _) => pure ()
    | some _ => throwError "scalar-byte signature check is not a theorem: {name}"
    | none => throwError "missing scalar-byte signature theorem: {name}"
  for name in sourceNames do
    unless env.contains name do
      throwError "missing scalar-byte source declaration: {name}"
  let mut sourceCount := 0
  let mut privateCount := 0
  let mut testCount := 0
  for (name, info) in env.constants.toList do
    let publicName := privateToUserName name
    let text := publicName.toString
    let helperRelevant := text.startsWith "SimpleC.SL.ArrayLib.ArrayLibSig.scalar_"
    let sourceRelevant := helperRelevant ||
      sourceNames.any (fun source => source.isPrefixOf publicName)
    let testRelevant := text.startsWith "ScalarByteBridgeTests."
    if sourceRelevant || testRelevant then
      if sourceRelevant then sourceCount := sourceCount + 1
      if helperRelevant then privateCount := privateCount + 1
      if testRelevant then testCount := testCount + 1
      match info with
      | .axiomInfo _ => throwError "scalar-byte source/test axiom: {name}"
      | _ => pure ()
      for ax in (← collectAxioms name) do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} depends on unexpected axiom {ax}"
  unless sourceNames.size = 28 && sourceCount ≥ 28 && privateCount ≥ 12 && testCount ≥ 34 do
    throwError "incomplete scalar-byte audit: sources={sourceCount}, helpers={privateCount}, tests={testCount}"
  logInfo m!"Scalar-byte bridges: 28 complete signatures; {sourceCount} source declarations including {privateCount} private helpers, and {testCount} tests audited without source axioms or sorryAx"
