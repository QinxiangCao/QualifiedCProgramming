import SimpleC.SL.ArrayLib
import Lean.PrivateName
import Lean.Util.CollectAxioms

set_option autoImplicit false
namespace ArrayHeadNotationTests
open AUXLib
open SimpleC.SL.CArch
open SimpleC.SL.ArrayLib.ArrayLibSig
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CNotation
open SimpleC.SL.StoreAux
open SimpleC.SL.StoreAux.StoreLibSig
open SimpleC.SL.IntLib
open scoped SimpleC.SL.SAC

-- The normalization also holds for an arbitrary cell type and architecture,
-- not merely the two concrete notation fixtures below.
theorem full_unfold_signature :
    {Arch : CArchSig} → {Endian : CEndianSig} →
    {Rules : SeparationLogicSig} → {DP : DerivedPredSig Arch Endian Rules} →
    {SP : StoreLibSig Arch Endian Rules DP} →
    (self : ArrayFacade Arch Endian Rules DP SP) → (x n : Int) →
    (l : List self.A) → (a : self.A) →
    Rules.logic_equiv (self.full x n (a :: l))
      (Rules.sepcon (self.cell x a) (self.seg x 1 n l)) :=
  @ArrayFacade.full_unfold

variable [ctx : SacContext]
private abbrev R := ctx.CRules
variable {D : DerivedPredSigCompat.Sig R} {S : StoreLibSigCompat R D}

theorem int_head_valid (p n v : Int) (l : List Int) :
    (IntArray Arch32 BigEndian R D S).full p n (v :: l) |--
      “ v ≤ Int.max_signed ” := by
  rel_rw [(IntArray Arch32 BigEndian R D S).full_unfold]
  prop_apply (valid_store_int (Arch := Arch32) (Endian := BigEndian) R p v)
  Intros_p hstore
  entailer!

theorem ptr_head_valid (p n v : Int) (l : List Int) :
    (PtrArray Arch32 BigEndian R D S).full p n (v :: l) |--
      “ DerivedPredSig.valid_ptr_value Arch32 v ” := by
  rel_rw [(PtrArray Arch32 BigEndian R D S).full_unfold]
  prop_apply (valid_store_ptr (Arch := Arch32) (Endian := BigEndian) R p v)
  Intros_p hstore
  entailer!

theorem int_mixed_some (p lo hi v : Int) (l : List (Option Int)) :
    (IntArray Arch32 BigEndian R D S).mixed_seg p lo hi (some v :: l) |--
      ((p + lo * 4) # INT |-> v) **
        (IntArray Arch32 BigEndian R D S).mixed_seg p (lo + 1) hi l := by
  rel_rw [(IntArray Arch32 BigEndian R D S).mixed_seg_unfold]
  cancel

theorem int_mixed_none (p lo hi : Int) (l : List (Option Int)) :
    (IntArray Arch32 BigEndian R D S).mixed_seg p lo hi (none :: l) |--
      ((p + lo * 4) # INT |->_) **
        (IntArray Arch32 BigEndian R D S).mixed_seg p (lo + 1) hi l := by
  rel_rw [(IntArray Arch32 BigEndian R D S).mixed_seg_unfold]
  cancel

end ArrayHeadNotationTests

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for name in #[`ArrayHeadNotationTests.full_unfold_signature,
      `ArrayHeadNotationTests.int_head_valid, `ArrayHeadNotationTests.ptr_head_valid,
      `ArrayHeadNotationTests.int_mixed_some, `ArrayHeadNotationTests.int_mixed_none] do
    match env.find? name with
    | some (.thmInfo _) => pure ()
    | _ => throwError "missing array head notation theorem: {name}"
    for ax in (← collectAxioms name) do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on unexpected axiom {ax}"
  logInfo "Int/Ptr full_unfold and mixed Some/None heads support direct storage notation"
