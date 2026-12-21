import SimpleC.SL.ArrayLib
import SimpleC.SL.PtrArray2Lib
import Lean.PrivateName
import Lean.Util.CollectAxioms

-- Public array facts must accept storage notation without unfolding cells,
-- addresses or indexed folds in a consumer proof.
set_option autoImplicit false

namespace ArrayNotationTests
open AUXLib
open SimpleC.SL.CArch
open SimpleC.SL.ArrayLib.ArrayLibSig
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CNotation
open SimpleC.SL.StoreAux
open SimpleC.SL.PtrArray2Lib.PtrArray2LibSig
open scoped SimpleC.SL.SAC

variable [ctx : SacContext]
private abbrev R := ctx.CRules
variable {D : DerivedPredSigCompat.Sig R} {S : StoreLibSigCompat R D}

theorem Char_at_notation (p i v : Int) :
    (CharArray Arch32 BigEndian R D S).at_ p i v = ((p + i * 1) # CHAR |-> v) := rfl

theorem Char_undef_at_notation (p i : Int) :
    (CharArray Arch32 BigEndian R D S).undef_at p i = ((p + i * 1) # CHAR |->_) := rfl

theorem Char_full_split (p i n a : Int) (l : List Int) (h : 0 ≤ i ∧ i < n) :
    (CharArray Arch32 BigEndian R D S).full p n l |--
      ((p + i * 1) # CHAR |-> Znth i l a) **
        (CharArray Arch32 BigEndian R D S).missing_i p i 0 n l := by
  sep_apply ((CharArray Arch32 BigEndian R D S).full_split_to_missing_i p i n l a h)
  cancel

theorem Char_seg_split (p lo i n a : Int) (l : List Int) (h : lo ≤ i ∧ i < n) :
    (CharArray Arch32 BigEndian R D S).seg p lo n l |--
      ((p + i * 1) # CHAR |-> Znth (i - lo) l a) **
        (CharArray Arch32 BigEndian R D S).missing_i p i lo n l := by
  sep_apply ((CharArray Arch32 BigEndian R D S).seg_split_to_missing_i p lo i n l a h)
  cancel

theorem Char_full_merge (p i n v : Int) (l : List Int) (h : 0 ≤ i ∧ i < n) :
    ((p + i * 1) # CHAR |-> v) ** (CharArray Arch32 BigEndian R D S).missing_i p i 0 n l |--
      (CharArray Arch32 BigEndian R D S).full p n (replace_Znth i v l) := by
  sep_apply ((CharArray Arch32 BigEndian R D S).missing_i_merge_to_full p i n v l h)
  cancel

theorem Char_seg_merge (p lo i n v : Int) (l : List Int) (h : lo ≤ i ∧ i < n) :
    ((p + i * 1) # CHAR |-> v) ** (CharArray Arch32 BigEndian R D S).missing_i p i lo n l |--
      (CharArray Arch32 BigEndian R D S).seg p lo n (replace_Znth (i - lo) v l) := by
  sep_apply ((CharArray Arch32 BigEndian R D S).missing_i_merge_to_seg p lo i n v l h)
  cancel

theorem Char_shape_merge (p i n v : Int) (h : 0 ≤ i ∧ i < n) :
    ((p + i * 1) # CHAR |-> v) ** (CharArray Arch32 BigEndian R D S).missing_i_shape p i 0 n |--
      (CharArray Arch32 BigEndian R D S).full_shape p n := by
  sep_apply ((CharArray Arch32 BigEndian R D S).missing_i_shape_merge_to_full_shape p i n v h)
  cancel

theorem Char_undef_split (p i n : Int) (h : 0 ≤ i ∧ i < n) :
    (CharArray Arch32 BigEndian R D S).undef_full p n |--
      ((p + i * 1) # CHAR |->_) ** (CharArray Arch32 BigEndian R D S).undef_missing_i p i 0 n := by
  sep_apply ((CharArray Arch32 BigEndian R D S).undef_full_split_to_undef_missing_i p i n h)
  cancel

theorem Char_undef_merge (p i n : Int) (h : 0 ≤ i ∧ i < n) :
    ((p + i * 1) # CHAR |->_) ** (CharArray Arch32 BigEndian R D S).undef_missing_i p i 0 n |--
      (CharArray Arch32 BigEndian R D S).undef_full p n := by
  sep_apply ((CharArray Arch32 BigEndian R D S).undef_missing_i_merge_to_undef_full p i n h)
  cancel

theorem Int_at_notation (p i v : Int) :
    (IntArray Arch32 BigEndian R D S).at_ p i v = ((p + i * 4) # INT |-> v) := rfl

theorem Int_undef_at_notation (p i : Int) :
    (IntArray Arch32 BigEndian R D S).undef_at p i = ((p + i * 4) # INT |->_) := rfl

theorem Int_full_split (p i n a : Int) (l : List Int) (h : 0 ≤ i ∧ i < n) :
    (IntArray Arch32 BigEndian R D S).full p n l |--
      ((p + i * 4) # INT |-> Znth i l a) **
        (IntArray Arch32 BigEndian R D S).missing_i p i 0 n l := by
  sep_apply ((IntArray Arch32 BigEndian R D S).full_split_to_missing_i p i n l a h)
  cancel

theorem Int_seg_split (p lo i n a : Int) (l : List Int) (h : lo ≤ i ∧ i < n) :
    (IntArray Arch32 BigEndian R D S).seg p lo n l |--
      ((p + i * 4) # INT |-> Znth (i - lo) l a) **
        (IntArray Arch32 BigEndian R D S).missing_i p i lo n l := by
  sep_apply ((IntArray Arch32 BigEndian R D S).seg_split_to_missing_i p lo i n l a h)
  cancel

theorem Int_full_merge (p i n v : Int) (l : List Int) (h : 0 ≤ i ∧ i < n) :
    ((p + i * 4) # INT |-> v) ** (IntArray Arch32 BigEndian R D S).missing_i p i 0 n l |--
      (IntArray Arch32 BigEndian R D S).full p n (replace_Znth i v l) := by
  sep_apply ((IntArray Arch32 BigEndian R D S).missing_i_merge_to_full p i n v l h)
  cancel

theorem Int_seg_merge (p lo i n v : Int) (l : List Int) (h : lo ≤ i ∧ i < n) :
    ((p + i * 4) # INT |-> v) ** (IntArray Arch32 BigEndian R D S).missing_i p i lo n l |--
      (IntArray Arch32 BigEndian R D S).seg p lo n (replace_Znth (i - lo) v l) := by
  sep_apply ((IntArray Arch32 BigEndian R D S).missing_i_merge_to_seg p lo i n v l h)
  cancel

theorem Int_shape_merge (p i n v : Int) (h : 0 ≤ i ∧ i < n) :
    ((p + i * 4) # INT |-> v) ** (IntArray Arch32 BigEndian R D S).missing_i_shape p i 0 n |--
      (IntArray Arch32 BigEndian R D S).full_shape p n := by
  sep_apply ((IntArray Arch32 BigEndian R D S).missing_i_shape_merge_to_full_shape p i n v h)
  cancel

theorem Int_undef_split (p i n : Int) (h : 0 ≤ i ∧ i < n) :
    (IntArray Arch32 BigEndian R D S).undef_full p n |--
      ((p + i * 4) # INT |->_) ** (IntArray Arch32 BigEndian R D S).undef_missing_i p i 0 n := by
  sep_apply ((IntArray Arch32 BigEndian R D S).undef_full_split_to_undef_missing_i p i n h)
  cancel

theorem Int_undef_merge (p i n : Int) (h : 0 ≤ i ∧ i < n) :
    ((p + i * 4) # INT |->_) ** (IntArray Arch32 BigEndian R D S).undef_missing_i p i 0 n |--
      (IntArray Arch32 BigEndian R D S).undef_full p n := by
  sep_apply ((IntArray Arch32 BigEndian R D S).undef_missing_i_merge_to_undef_full p i n h)
  cancel

theorem UInt_at_notation (p i v : Int) :
    (UIntArray Arch32 BigEndian R D S).at_ p i v = ((p + i * 4) # UINT |-> v) := rfl

theorem UInt_undef_at_notation (p i : Int) :
    (UIntArray Arch32 BigEndian R D S).undef_at p i = ((p + i * 4) # UINT |->_) := rfl

theorem UInt_full_split (p i n a : Int) (l : List Int) (h : 0 ≤ i ∧ i < n) :
    (UIntArray Arch32 BigEndian R D S).full p n l |--
      ((p + i * 4) # UINT |-> Znth i l a) **
        (UIntArray Arch32 BigEndian R D S).missing_i p i 0 n l := by
  sep_apply ((UIntArray Arch32 BigEndian R D S).full_split_to_missing_i p i n l a h)
  cancel

theorem UInt_seg_split (p lo i n a : Int) (l : List Int) (h : lo ≤ i ∧ i < n) :
    (UIntArray Arch32 BigEndian R D S).seg p lo n l |--
      ((p + i * 4) # UINT |-> Znth (i - lo) l a) **
        (UIntArray Arch32 BigEndian R D S).missing_i p i lo n l := by
  sep_apply ((UIntArray Arch32 BigEndian R D S).seg_split_to_missing_i p lo i n l a h)
  cancel

theorem UInt_full_merge (p i n v : Int) (l : List Int) (h : 0 ≤ i ∧ i < n) :
    ((p + i * 4) # UINT |-> v) ** (UIntArray Arch32 BigEndian R D S).missing_i p i 0 n l |--
      (UIntArray Arch32 BigEndian R D S).full p n (replace_Znth i v l) := by
  sep_apply ((UIntArray Arch32 BigEndian R D S).missing_i_merge_to_full p i n v l h)
  cancel

theorem UInt_seg_merge (p lo i n v : Int) (l : List Int) (h : lo ≤ i ∧ i < n) :
    ((p + i * 4) # UINT |-> v) ** (UIntArray Arch32 BigEndian R D S).missing_i p i lo n l |--
      (UIntArray Arch32 BigEndian R D S).seg p lo n (replace_Znth (i - lo) v l) := by
  sep_apply ((UIntArray Arch32 BigEndian R D S).missing_i_merge_to_seg p lo i n v l h)
  cancel

theorem UInt_shape_merge (p i n v : Int) (h : 0 ≤ i ∧ i < n) :
    ((p + i * 4) # UINT |-> v) ** (UIntArray Arch32 BigEndian R D S).missing_i_shape p i 0 n |--
      (UIntArray Arch32 BigEndian R D S).full_shape p n := by
  sep_apply ((UIntArray Arch32 BigEndian R D S).missing_i_shape_merge_to_full_shape p i n v h)
  cancel

theorem UInt_undef_split (p i n : Int) (h : 0 ≤ i ∧ i < n) :
    (UIntArray Arch32 BigEndian R D S).undef_full p n |--
      ((p + i * 4) # UINT |->_) ** (UIntArray Arch32 BigEndian R D S).undef_missing_i p i 0 n := by
  sep_apply ((UIntArray Arch32 BigEndian R D S).undef_full_split_to_undef_missing_i p i n h)
  cancel

theorem UInt_undef_merge (p i n : Int) (h : 0 ≤ i ∧ i < n) :
    ((p + i * 4) # UINT |->_) ** (UIntArray Arch32 BigEndian R D S).undef_missing_i p i 0 n |--
      (UIntArray Arch32 BigEndian R D S).undef_full p n := by
  sep_apply ((UIntArray Arch32 BigEndian R D S).undef_missing_i_merge_to_undef_full p i n h)
  cancel

theorem Ptr_at_notation (p i v : Int) :
    (PtrArray Arch32 BigEndian R D S).at_ p i v = ((p + i * 4) # PTR |-> v) := rfl

theorem Ptr_undef_at_notation (p i : Int) :
    (PtrArray Arch32 BigEndian R D S).undef_at p i = ((p + i * 4) # PTR |->_) := rfl

theorem Ptr_full_split (p i n a : Int) (l : List Int) (h : 0 ≤ i ∧ i < n) :
    (PtrArray Arch32 BigEndian R D S).full p n l |--
      ((p + i * 4) # PTR |-> Znth i l a) **
        (PtrArray Arch32 BigEndian R D S).missing_i p i 0 n l := by
  sep_apply ((PtrArray Arch32 BigEndian R D S).full_split_to_missing_i p i n l a h)
  cancel

theorem Ptr_seg_split (p lo i n a : Int) (l : List Int) (h : lo ≤ i ∧ i < n) :
    (PtrArray Arch32 BigEndian R D S).seg p lo n l |--
      ((p + i * 4) # PTR |-> Znth (i - lo) l a) **
        (PtrArray Arch32 BigEndian R D S).missing_i p i lo n l := by
  sep_apply ((PtrArray Arch32 BigEndian R D S).seg_split_to_missing_i p lo i n l a h)
  cancel

theorem Ptr_full_merge (p i n v : Int) (l : List Int) (h : 0 ≤ i ∧ i < n) :
    ((p + i * 4) # PTR |-> v) ** (PtrArray Arch32 BigEndian R D S).missing_i p i 0 n l |--
      (PtrArray Arch32 BigEndian R D S).full p n (replace_Znth i v l) := by
  sep_apply ((PtrArray Arch32 BigEndian R D S).missing_i_merge_to_full p i n v l h)
  cancel

theorem Ptr_seg_merge (p lo i n v : Int) (l : List Int) (h : lo ≤ i ∧ i < n) :
    ((p + i * 4) # PTR |-> v) ** (PtrArray Arch32 BigEndian R D S).missing_i p i lo n l |--
      (PtrArray Arch32 BigEndian R D S).seg p lo n (replace_Znth (i - lo) v l) := by
  sep_apply ((PtrArray Arch32 BigEndian R D S).missing_i_merge_to_seg p lo i n v l h)
  cancel

theorem Ptr_shape_merge (p i n v : Int) (h : 0 ≤ i ∧ i < n) :
    ((p + i * 4) # PTR |-> v) ** (PtrArray Arch32 BigEndian R D S).missing_i_shape p i 0 n |--
      (PtrArray Arch32 BigEndian R D S).full_shape p n := by
  sep_apply ((PtrArray Arch32 BigEndian R D S).missing_i_shape_merge_to_full_shape p i n v h)
  cancel

theorem Ptr_undef_split (p i n : Int) (h : 0 ≤ i ∧ i < n) :
    (PtrArray Arch32 BigEndian R D S).undef_full p n |--
      ((p + i * 4) # PTR |->_) ** (PtrArray Arch32 BigEndian R D S).undef_missing_i p i 0 n := by
  sep_apply ((PtrArray Arch32 BigEndian R D S).undef_full_split_to_undef_missing_i p i n h)
  cancel

theorem Ptr_undef_merge (p i n : Int) (h : 0 ≤ i ∧ i < n) :
    ((p + i * 4) # PTR |->_) ** (PtrArray Arch32 BigEndian R D S).undef_missing_i p i 0 n |--
      (PtrArray Arch32 BigEndian R D S).undef_full p n := by
  sep_apply ((PtrArray Arch32 BigEndian R D S).undef_missing_i_merge_to_undef_full p i n h)
  cancel

theorem Ptr_full_merge_framed (p i n v : Int) (l : List Int) (P : R.expr)
    (h : 0 ≤ i ∧ i < n) :
    P ** (((p + i * 4) # PTR |-> v) ** (PtrArray Arch32 BigEndian R D S).missing_i p i 0 n l) |--
      P ** (PtrArray Arch32 BigEndian R D S).full p n (replace_Znth i v l) := by
  sep_apply ((PtrArray Arch32 BigEndian R D S).missing_i_merge_to_full p i n v l h)
  cancel

theorem PtrRows_split (p i n : Int) (rows : List (List Int)) (h : 0 ≤ i ∧ i < n) :
    (IntPtrArray2 Arch32 BigEndian R D S).full p n rows |--
      R.exp Int (fun q =>
        (((p + i * 4) # PTR |-> q) **
          (IntArray Arch32 BigEndian R D S).full q (Zlength (Znth i rows [])) (Znth i rows [])) **
        (IntPtrArray2 Arch32 BigEndian R D S).missing_i p n i q rows) :=
  (IntPtrArray2 Arch32 BigEndian R D S).full_split_to_missing_i p i n rows h

theorem PtrRows_merge (p i n q : Int) (rows : List (List Int)) (row : List Int)
    (h : 0 ≤ i ∧ i < n) :
    (((p + i * 4) # PTR |-> q) ** (IntArray Arch32 BigEndian R D S).full q (Zlength row) row) **
      (IntPtrArray2 Arch32 BigEndian R D S).missing_i p n i q rows |--
        (IntPtrArray2 Arch32 BigEndian R D S).full p n (replace_Znth i row rows) := by
  sep_apply ((IntPtrArray2 Arch32 BigEndian R D S).missing_i_merge_to_full p i n q rows row h)
  cancel

theorem PtrRows_mixed_split (p i n : Int) (rows : List (List (Option Int)))
    (h : 0 ≤ i ∧ i < n) :
    (IntPtrArray2 Arch32 BigEndian R D S).mixed_full p n rows |--
      R.exp Int (fun q =>
        (((p + i * 4) # PTR |-> q) **
          (IntArray Arch32 BigEndian R D S).mixed_full q (Zlength (Znth i rows [])) (Znth i rows [])) **
        (IntPtrArray2 Arch32 BigEndian R D S).mixed_missing_i p n i q rows) :=
  (IntPtrArray2 Arch32 BigEndian R D S).mixed_full_split_to_mixed_missing_i p i n rows h

theorem PtrRows_mixed_merge (p i n q : Int) (rows : List (List (Option Int)))
    (row : List (Option Int)) (h : 0 ≤ i ∧ i < n) :
    (((p + i * 4) # PTR |-> q) ** (IntArray Arch32 BigEndian R D S).mixed_full q (Zlength row) row) **
      (IntPtrArray2 Arch32 BigEndian R D S).mixed_missing_i p n i q rows |--
        (IntPtrArray2 Arch32 BigEndian R D S).mixed_full p n (replace_Znth i row rows) := by
  sep_apply ((IntPtrArray2 Arch32 BigEndian R D S).mixed_missing_i_merge_to_mixed_full p i n q rows row h)
  cancel

end ArrayNotationTests

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let expected : Array Name := #[
    `ArrayNotationTests.Char_at_notation, `ArrayNotationTests.Char_undef_at_notation, `ArrayNotationTests.Char_full_split,
    `ArrayNotationTests.Char_seg_split, `ArrayNotationTests.Char_full_merge, `ArrayNotationTests.Char_seg_merge,
    `ArrayNotationTests.Char_shape_merge, `ArrayNotationTests.Char_undef_split, `ArrayNotationTests.Char_undef_merge,
    `ArrayNotationTests.Int_at_notation, `ArrayNotationTests.Int_undef_at_notation, `ArrayNotationTests.Int_full_split,
    `ArrayNotationTests.Int_seg_split, `ArrayNotationTests.Int_full_merge, `ArrayNotationTests.Int_seg_merge,
    `ArrayNotationTests.Int_shape_merge, `ArrayNotationTests.Int_undef_split, `ArrayNotationTests.Int_undef_merge,
    `ArrayNotationTests.UInt_at_notation, `ArrayNotationTests.UInt_undef_at_notation, `ArrayNotationTests.UInt_full_split,
    `ArrayNotationTests.UInt_seg_split, `ArrayNotationTests.UInt_full_merge, `ArrayNotationTests.UInt_seg_merge,
    `ArrayNotationTests.UInt_shape_merge, `ArrayNotationTests.UInt_undef_split, `ArrayNotationTests.UInt_undef_merge,
    `ArrayNotationTests.Ptr_at_notation, `ArrayNotationTests.Ptr_undef_at_notation, `ArrayNotationTests.Ptr_full_split,
    `ArrayNotationTests.Ptr_seg_split, `ArrayNotationTests.Ptr_full_merge, `ArrayNotationTests.Ptr_seg_merge,
    `ArrayNotationTests.Ptr_shape_merge, `ArrayNotationTests.Ptr_undef_split, `ArrayNotationTests.Ptr_undef_merge,
    `ArrayNotationTests.Ptr_full_merge_framed, `ArrayNotationTests.PtrRows_split,
    `ArrayNotationTests.PtrRows_merge, `ArrayNotationTests.PtrRows_mixed_split,
    `ArrayNotationTests.PtrRows_mixed_merge
  ]
  for name in expected do
    match env.find? name with
    | some (.thmInfo _) => pure ()
    | _ => throwError "missing array notation theorem: {name}"
  let mut count := 0
  for (name, info) in env.constants.toList do
    if (`ArrayNotationTests).isPrefixOf (privateToUserName name) then
      count := count + 1
      match info with
      | .axiomInfo _ => throwError "array notation test axiom: {name}"
      | _ => pure ()
      for ax in (← collectAxioms name) do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} depends on unexpected axiom {ax}"
  unless count ≥ 41 do
    throwError "array notation coverage incomplete: {count}"
  logInfo m!"Array notation contracts: 41 tests including framed pointers and four pointer-row rules; {count} declarations audited without source axioms or sorryAx"
