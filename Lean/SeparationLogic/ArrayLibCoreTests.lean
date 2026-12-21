import SimpleC.SL.ArrayLibCore
import SimpleC.SL.Array2LibCore
import SimpleC.SL.Array3LibCore
import SimpleC.SL.PtrArray2LibCore
import Lean.PrivateName
import Lean.Util.CollectAxioms

namespace ArrayLibCoreTests

open SimpleC.SL.CArch
open SimpleC.SL.CommonAssertion
open SimpleC.SL.StoreAux
open SimpleC.SL.ArrayLibCore
open SimpleC.SL.ArrayLibCore.ArrayLibCoreSig

open Lean Elab Command

-- Rocq's shared CellLaws record packages these same three fields. Lean's
-- ELEMENT_CELL is already a single parameterized structure, independent of
-- a generative module instance; no second per-array laws type is needed.
def exact_cell_constructor_signature :
    (Arch : CArchSig) → (Endian : CEndianSig) → (R : SeparationLogicSig) →
    (D : DerivedPredSig Arch Endian R) → (S : StoreLibSig Arch Endian R D) →
    (A : Type) → (sizeA : Int) → (cell : Int → A → R.expr) →
    (undef_cell : Int → R.expr) →
    (∀ p a, R.derivable1 (cell p a) (undef_cell p)) →
    (∀ p a, R.derivable1 (cell p a) (DerivedPredSig.store_align_n Arch R sizeA)) →
    (∀ p, R.derivable1 (undef_cell p) (DerivedPredSig.store_align_n Arch R sizeA)) →
    ELEMENT_CELL Arch Endian R D S := @ELEMENT_CELL.mk

private def resolveApiDecls (ids : Array Syntax) : CommandElabM (Array Name) :=
  ids.mapM fun id => liftCoreM <| realizeGlobalConstNoOverloadWithInfo id

private def apiTypeHash (names : Array Name) : CommandElabM UInt64 := do
  let env <- getEnv
  let mut result := hash names.size
  for name in names do
    let some info := env.find? name
      | throwError "ArrayLib core API declaration '{name}' is missing"
    result := mixHash result (mixHash (hash name) (hash info.type))
  pure result

syntax (name := checkArrayLibCoreContract)
  "#check_array_lib_core_contract " "[" ident,* "]" " => " num : command

elab_rules : command
  | `(#check_array_lib_core_contract [$ids:ident,*] => $expected:num) => do
      let names <- resolveApiDecls ids
      let some expected := expected.raw.isNatLit?
        | throwErrorAt expected "expected a natural-number API type hash"
      let actual <- apiTypeHash names
      unless actual = expected.toUInt64 do
        throwError "ArrayLib core API type hash changed: expected {expected}, got {actual}"
      logInfo m!"ArrayLib core API contract verified for {names.size} declarations"

-- This manifest freezes every public declaration checked below, including full
-- types, binder order and argument visibility.
-- mixed_seg_unfold exposes Rocq's match on cell/undef_cell, not mixed_at.
#check_array_lib_core_contract [
  ArrayLibCoreSig,
  ArrayLibCoreSig.canonical,
  ELEMENT_CELL,
  ArrayLib.index_addr,
  ArrayLib.at_,
  ArrayLib.undef_at,
  ArrayLib.mixed_at,
  ArrayLib.at_zero,
  ArrayLib.undef_at_zero,
  ArrayLib.at_shift,
  ArrayLib.undef_at_shift,
  ArrayLib.seg,
  ArrayLib.missing_i,
  ArrayLib.full,
  ArrayLib.undef_seg,
  ArrayLib.undef_missing_i,
  ArrayLib.undef_full,
  ArrayLib.seg_shape,
  ArrayLib.missing_i_shape,
  ArrayLib.full_shape,
  ArrayLib.mixed_seg,
  ArrayLib.mixed_missing_i,
  ArrayLib.mixed_full,
  store_array_rec_length,
  store_array_rec_Zlength,
  store_array_rec_nil,
  store_array_rec_valid,
  store_array_length,
  store_array_Zlength,
  store_array_valid,
  store_array_missing_i_rec_length,
  store_array_missing_i_rec_Zlength,
  store_array_missing_i_rec_valid,
  store_array_missing_i_valid,
  store_array_rec_split_to_missing_i,
  store_array_split_to_missing_i,
  store_array_missing_i_merge_to_rec,
  store_array_missing_i_merge_to_array,
  ArrayLib.mixed_at_to_undef_at,
  ArrayLib.mixed_at_shift,
  ArrayLib.seg_length,
  ArrayLib.seg_Zlength,
  ArrayLib.seg_nil,
  ArrayLib.seg_single,
  ArrayLib.mixed_seg_single,
  ArrayLib.undef_seg_single,
  ArrayLib.seg_shape_single,
  ArrayLib.full_length,
  ArrayLib.full_Zlength,
  ArrayLib.mixed_seg_length,
  ArrayLib.mixed_seg_Zlength,
  ArrayLib.mixed_seg_nil,
  ArrayLib.mixed_full_length,
  ArrayLib.mixed_full_Zlength,
  ArrayLib.mixed_missing_i_length,
  ArrayLib.mixed_missing_i_Zlength,
  ArrayLib.missing_i_length,
  ArrayLib.missing_i_Zlength,
  ArrayLib.seg_valid,
  ArrayLib.mixed_seg_valid,
  ArrayLib.undef_seg_valid,
  ArrayLib.seg_shape_valid,
  ArrayLib.seg_empty,
  ArrayLib.mixed_seg_empty,
  ArrayLib.undef_seg_empty,
  ArrayLib.seg_shape_empty,
  ArrayLib.seg_unfold,
  ArrayLib.mixed_seg_unfold,
  ArrayLib.undef_seg_unfold,
  ArrayLib.seg_shape_unfold,
  ArrayLib.missing_i_empty,
  ArrayLib.mixed_missing_i_empty,
  ArrayLib.undef_missing_i_empty,
  ArrayLib.missing_i_shape_empty,
  ArrayLib.missing_i_unfold,
  ArrayLib.mixed_missing_i_unfold,
  ArrayLib.undef_missing_i_unfold,
  ArrayLib.missing_i_shape_unfold,
  ArrayLib.full_empty,
  ArrayLib.mixed_full_empty,
  ArrayLib.undef_full_empty,
  ArrayLib.full_shape_empty,
  ArrayLib.full_unfold,
  ArrayLib.mixed_full_unfold,
  ArrayLib.undef_full_unfold,
  ArrayLib.full_shape_unfold,
  ArrayLib.full_to_seg,
  ArrayLib.undef_full_to_undef_seg,
  ArrayLib.full_shape_to_seg_shape,
  ArrayLib.mixed_full_to_mixed_seg,
  ArrayLib.seg_to_mixed_seg,
  ArrayLib.full_to_mixed_seg,
  ArrayLib.mixed_seg_to_seg,
  ArrayLib.missing_i_to_mixed_missing_i,
  ArrayLib.mixed_missing_i_to_missing_i,
  ArrayLib.undef_seg_to_mixed_seg,
  ArrayLib.undef_full_to_mixed_seg,
  ArrayLib.seg_shift,
  ArrayLib.mixed_seg_shift,
  ArrayLib.seg_0_shift,
  ArrayLib.mixed_seg_0_shift,
  ArrayLib.undef_seg_shift,
  ArrayLib.undef_seg_0_shift,
  ArrayLib.seg_shape_shift,
  ArrayLib.seg_shape_0_shift,
  ArrayLib.seg_to_full,
  ArrayLib.mixed_seg_to_mixed_full,
  ArrayLib.mixed_full_to_full,
  ArrayLib.full_to_mixed_full,
  ArrayLib.undef_full_to_mixed_full,
  ArrayLib.seg_to_undef_seg,
  ArrayLib.mixed_seg_to_undef_seg,
  ArrayLib.seg_to_seg_shape,
  ArrayLib.seg_shape_to_seg,
  ArrayLib.full_shape_to_full,
  ArrayLib.undef_seg_to_undef_full,
  ArrayLib.seg_shape_to_full_shape,
  ArrayLib.missing_i_to_seg_head,
  ArrayLib.mixed_missing_i_to_mixed_seg_head,
  ArrayLib.undef_missing_i_to_undef_seg_head,
  ArrayLib.missing_i_shape_to_seg_shape_head,
  ArrayLib.missing_i_to_seg_tail,
  ArrayLib.mixed_missing_i_to_mixed_seg_tail,
  ArrayLib.undef_missing_i_to_undef_seg_tail,
  ArrayLib.missing_i_shape_to_seg_shape_tail,
  ArrayLib.missing_i_to_undef_missing_i,
  ArrayLib.mixed_missing_i_to_undef_missing_i,
  ArrayLib.undef_missing_i_to_mixed_missing_i,
  ArrayLib.missing_i_to_missing_i_shape,
  ArrayLib.full_to_undef_full,
  ArrayLib.mixed_seg_to_undef_full,
  ArrayLib.mixed_full_to_undef_seg,
  ArrayLib.mixed_full_to_undef_full,
  ArrayLib.full_to_full_shape,
  ArrayLibCoreSig.repeat_Z,
  ArrayLibCoreSig.repeat_Z_tail,
  ArrayLibCoreSig.SingleSome,
  ArrayLib.seg_shape_to_undef_seg,
  ArrayLib.full_shape_to_undef_full,
  ArrayLib.undef_seg_to_align,
  ArrayLib.seg_to_align,
  ArrayLib.mixed_seg_to_align,
  ArrayLib.seg_shape_to_align,
  ArrayLib.full_to_align,
  ArrayLib.mixed_full_to_align,
  ArrayLib.undef_full_to_align,
  ArrayLib.full_shape_to_align,
  ArrayLib.undef_full_valid,
  ArrayLib.full_shape_valid,
  ArrayLib.seg_length_range,
  ArrayLib.mixed_seg_length_range,
  ArrayLib.undef_seg_length_range,
  ArrayLib.seg_shape_length_range,
  ArrayLib.full_length_range,
  ArrayLib.mixed_full_length_range,
  ArrayLib.undef_full_length_range,
  ArrayLib.full_shape_length_range,
  ArrayLib.seg_split_to_missing_i,
  ArrayLib.full_split_to_missing_i,
  ArrayLib.mixed_seg_split_to_mixed_missing_i,
  ArrayLib.mixed_full_split_to_mixed_missing_i,
  ArrayLib.missing_i_merge_to_seg,
  ArrayLib.missing_i_merge_to_full,
  ArrayLib.mixed_missing_i_merge_to_mixed_seg,
  ArrayLib.mixed_missing_i_merge_to_mixed_full,
  ArrayLib.undef_seg_split_to_undef_missing_i,
  ArrayLib.undef_full_split_to_undef_missing_i,
  ArrayLib.undef_missing_i_merge_to_undef_seg,
  ArrayLib.undef_missing_i_merge_to_undef_full,
  ArrayLib.mixed_seg_split_to_undef_missing_i,
  ArrayLib.mixed_full_split_to_undef_missing_i,
  ArrayLib.mixed_missing_i_merge_to_undef_seg,
  ArrayLib.mixed_missing_i_merge_to_undef_full,
  ArrayLib.seg_shape_split_to_missing_i_shape,
  ArrayLib.full_shape_split_to_missing_i_shape,
  ArrayLib.missing_i_shape_merge_to_seg_shape,
  ArrayLib.missing_i_shape_merge_to_full_shape,
  ArrayLib.seg_split_to_seg,
  ArrayLib.mixed_seg_split_to_mixed_seg,
  ArrayLib.undef_seg_split_to_undef_seg,
  ArrayLib.seg_shape_split_to_seg_shape,
  ArrayLib.full_split_to_seg,
  ArrayLib.mixed_full_split_to_mixed_seg,
  ArrayLib.full_split_to_full,
  ArrayLib.mixed_full_split_to_mixed_full,
  ArrayLib.undef_full_split_to_undef_seg,
  ArrayLib.undef_full_split_to_undef_full,
  ArrayLib.full_shape_split_to_seg_shape,
  ArrayLib.full_shape_split_to_full_shape,
  ArrayLib.seg_merge_to_seg,
  ArrayLib.mixed_seg_merge_to_mixed_seg,
  ArrayLib.undef_seg_merge_to_undef_seg,
  ArrayLib.seg_shape_merge_to_seg_shape,
  ArrayLib.seg_merge_to_full,
  ArrayLib.mixed_seg_merge_to_mixed_full,
  ArrayLib.undef_seg_merge_to_undef_full,
  ArrayLib.seg_shape_merge_to_full_shape,
  ArrayLib.full_merge_to_full,
  ArrayLib.mixed_full_merge_to_mixed_full,
  ArrayLib.undef_full_merge_to_undef_full,
  ArrayLib.full_shape_merge_to_full_shape
] => 6568608171613967767

#check ArrayLibCoreSig
#check ArrayLibCoreSig.canonical
#check ELEMENT_CELL
#check ArrayLib.mixed_at
#check ArrayLib.seg
#check ArrayLib.missing_i
#check ArrayLib.full
#check ArrayLib.undef_seg
#check ArrayLib.undef_missing_i
#check ArrayLib.undef_full
#check ArrayLib.seg_shape
#check ArrayLib.missing_i_shape
#check ArrayLib.full_shape
#check ArrayLib.mixed_seg
#check ArrayLib.mixed_missing_i
#check ArrayLib.mixed_full
#check store_array_rec_length
#check store_array_rec_Zlength
#check store_array_rec_nil
#check store_array_rec_valid
#check store_array_length
#check store_array_Zlength
#check store_array_valid
#check store_array_missing_i_rec_length
#check store_array_missing_i_rec_Zlength
#check store_array_missing_i_rec_valid
#check store_array_missing_i_valid
#check store_array_rec_split_to_missing_i
#check store_array_split_to_missing_i
#check store_array_missing_i_merge_to_rec
#check store_array_missing_i_merge_to_array
#check ArrayLib.mixed_at_to_undef_at
#check ArrayLib.mixed_at_shift
#check ArrayLib.seg_length
#check ArrayLib.seg_Zlength
#check ArrayLib.seg_nil
#check ArrayLib.seg_single
#check ArrayLib.mixed_seg_single
#check ArrayLib.undef_seg_single
#check ArrayLib.seg_shape_single
#check ArrayLib.full_length
#check ArrayLib.full_Zlength
#check ArrayLib.mixed_seg_length
#check ArrayLib.mixed_seg_Zlength
#check ArrayLib.mixed_seg_nil
#check ArrayLib.mixed_full_length
#check ArrayLib.mixed_full_Zlength
#check ArrayLib.mixed_missing_i_length
#check ArrayLib.mixed_missing_i_Zlength
#check ArrayLib.missing_i_length
#check ArrayLib.missing_i_Zlength
#check ArrayLib.seg_valid
#check ArrayLib.mixed_seg_valid
#check ArrayLib.undef_seg_valid
#check ArrayLib.seg_shape_valid
#check ArrayLib.seg_empty
#check ArrayLib.mixed_seg_empty
#check ArrayLib.undef_seg_empty
#check ArrayLib.seg_shape_empty
#check ArrayLib.seg_unfold
#check ArrayLib.mixed_seg_unfold
#check ArrayLib.undef_seg_unfold
#check ArrayLib.seg_shape_unfold
#check ArrayLib.missing_i_empty
#check ArrayLib.mixed_missing_i_empty
#check ArrayLib.undef_missing_i_empty
#check ArrayLib.missing_i_shape_empty
#check ArrayLib.missing_i_unfold
#check ArrayLib.mixed_missing_i_unfold
#check ArrayLib.undef_missing_i_unfold
#check ArrayLib.missing_i_shape_unfold
#check ArrayLib.full_empty
#check ArrayLib.mixed_full_empty
#check ArrayLib.undef_full_empty
#check ArrayLib.full_shape_empty
#check ArrayLib.full_unfold
#check ArrayLib.mixed_full_unfold
#check ArrayLib.undef_full_unfold
#check ArrayLib.full_shape_unfold
#check ArrayLib.full_to_seg
#check ArrayLib.undef_full_to_undef_seg
#check ArrayLib.full_shape_to_seg_shape
#check ArrayLib.mixed_full_to_mixed_seg
#check ArrayLib.seg_to_mixed_seg
#check ArrayLib.full_to_mixed_seg
#check ArrayLib.mixed_seg_to_seg
#check ArrayLib.missing_i_to_mixed_missing_i
#check ArrayLib.mixed_missing_i_to_missing_i
#check ArrayLib.undef_seg_to_mixed_seg
#check ArrayLib.undef_full_to_mixed_seg
#check ArrayLib.seg_shift
#check ArrayLib.mixed_seg_shift
#check ArrayLib.seg_0_shift
#check ArrayLib.mixed_seg_0_shift
#check ArrayLib.undef_seg_shift
#check ArrayLib.undef_seg_0_shift
#check ArrayLib.seg_shape_shift
#check ArrayLib.seg_shape_0_shift
#check ArrayLib.seg_to_full
#check ArrayLib.mixed_seg_to_mixed_full
#check ArrayLib.mixed_full_to_full
#check ArrayLib.full_to_mixed_full
#check ArrayLib.undef_full_to_mixed_full
#check ArrayLib.seg_to_undef_seg
#check ArrayLib.mixed_seg_to_undef_seg
#check ArrayLib.seg_to_seg_shape
#check ArrayLib.undef_seg_to_undef_full
#check ArrayLib.seg_shape_to_full_shape
#check ArrayLib.missing_i_to_seg_head
#check ArrayLib.mixed_missing_i_to_mixed_seg_head
#check ArrayLib.undef_missing_i_to_undef_seg_head
#check ArrayLib.missing_i_shape_to_seg_shape_head
#check ArrayLib.missing_i_to_seg_tail
#check ArrayLib.mixed_missing_i_to_mixed_seg_tail
#check ArrayLib.undef_missing_i_to_undef_seg_tail
#check ArrayLib.missing_i_shape_to_seg_shape_tail
#check ArrayLib.missing_i_to_undef_missing_i
#check ArrayLib.mixed_missing_i_to_undef_missing_i
#check ArrayLib.undef_missing_i_to_mixed_missing_i
#check ArrayLib.missing_i_to_missing_i_shape
#check ArrayLib.full_to_undef_full
#check ArrayLib.mixed_seg_to_undef_full
#check ArrayLib.mixed_full_to_undef_seg
#check ArrayLib.mixed_full_to_undef_full
#check ArrayLib.full_to_full_shape
#check ArrayLibCoreSig.repeat_Z
#check ArrayLibCoreSig.repeat_Z_tail
#check ArrayLibCoreSig.SingleSome

example : ArrayLibCoreSig.repeat_Z (A := Int) 7 3 = [7, 7, 7] := rfl

example : ArrayLibCoreSig.repeat_Z (A := Int) 7 (-3) = [] := rfl

example :
    ArrayLibCoreSig.repeat_Z (A := Int) 7 (2 + 1) =
      ArrayLibCoreSig.repeat_Z (A := Int) 7 2 ++ [7] := by
  exact ArrayLibCoreSig.repeat_Z_tail 7 2 (by omega)

#check ArrayLib.seg_shape_to_undef_seg
#check ArrayLib.full_shape_to_undef_full
#check ArrayLib.undef_seg_to_align
#check ArrayLib.seg_to_align
#check ArrayLib.mixed_seg_to_align
#check ArrayLib.seg_shape_to_align
#check ArrayLib.full_to_align
#check ArrayLib.mixed_full_to_align
#check ArrayLib.undef_full_to_align
#check ArrayLib.full_shape_to_align
#check ArrayLib.undef_full_valid
#check ArrayLib.full_shape_valid
#check ArrayLib.seg_length_range
#check ArrayLib.mixed_seg_length_range
#check ArrayLib.undef_seg_length_range
#check ArrayLib.seg_shape_length_range
#check ArrayLib.full_length_range
#check ArrayLib.mixed_full_length_range
#check ArrayLib.undef_full_length_range
#check ArrayLib.full_shape_length_range
#check ArrayLib.seg_split_to_missing_i
#check ArrayLib.full_split_to_missing_i
#check ArrayLib.mixed_seg_split_to_mixed_missing_i
#check ArrayLib.mixed_full_split_to_mixed_missing_i
#check ArrayLib.missing_i_merge_to_seg
#check ArrayLib.missing_i_merge_to_full
#check ArrayLib.mixed_missing_i_merge_to_mixed_seg
#check ArrayLib.mixed_missing_i_merge_to_mixed_full
#check ArrayLib.undef_seg_split_to_undef_missing_i
#check ArrayLib.undef_full_split_to_undef_missing_i
#check ArrayLib.undef_missing_i_merge_to_undef_seg
#check ArrayLib.undef_missing_i_merge_to_undef_full
#check ArrayLib.mixed_seg_split_to_undef_missing_i
#check ArrayLib.mixed_full_split_to_undef_missing_i
#check ArrayLib.mixed_missing_i_merge_to_undef_seg
#check ArrayLib.mixed_missing_i_merge_to_undef_full
#check ArrayLib.seg_shape_split_to_missing_i_shape
#check ArrayLib.full_shape_split_to_missing_i_shape
#check ArrayLib.missing_i_shape_merge_to_seg_shape
#check ArrayLib.missing_i_shape_merge_to_full_shape
#check ArrayLib.seg_split_to_seg
#check ArrayLib.mixed_seg_split_to_mixed_seg
#check ArrayLib.undef_seg_split_to_undef_seg
#check ArrayLib.seg_shape_split_to_seg_shape
#check ArrayLib.full_split_to_seg
#check ArrayLib.mixed_full_split_to_mixed_seg
#check ArrayLib.full_split_to_full
#check ArrayLib.mixed_full_split_to_mixed_full
#check ArrayLib.undef_full_split_to_undef_seg
#check ArrayLib.undef_full_split_to_undef_full
#check ArrayLib.full_shape_split_to_seg_shape
#check ArrayLib.full_shape_split_to_full_shape
#check ArrayLib.seg_merge_to_seg
#check ArrayLib.mixed_seg_merge_to_mixed_seg
#check ArrayLib.undef_seg_merge_to_undef_seg
#check ArrayLib.seg_shape_merge_to_seg_shape
#check ArrayLib.seg_merge_to_full
#check ArrayLib.mixed_seg_merge_to_mixed_full
#check ArrayLib.undef_seg_merge_to_undef_full
#check ArrayLib.seg_shape_merge_to_full_shape
#check ArrayLib.full_merge_to_full
#check ArrayLib.mixed_full_merge_to_mixed_full
#check ArrayLib.undef_full_merge_to_undef_full
#check ArrayLib.full_shape_merge_to_full_shape

namespace GeneralIndexedContracts

open AUXLib
open SimpleC.SL.CommonAssertion.DerivedPredSig

-- Complete @ types check arbitrary index predicates without a base address,
-- architecture, endian, element interface, or pointwise shift assumptions.
-- These are separate from the versioned public hash above, which also guards
-- argument visibility and binder order for the entire existing API.

def signature_store_array_rec_length :
    ∀ (CRules : SeparationLogicSig) (A : Type)
    (P : Int -> A -> CRules.expr) (lo hi : Int) (l : List A),
    CRules.derivable1 (indexed_seg CRules P lo hi l)
      (CRules.coq_prop (Int.ofNat l.length = hi - lo)) := @store_array_rec_length

def signature_store_array_rec_Zlength :
    ∀ (CRules : SeparationLogicSig) (A : Type)
    (P : Int -> A -> CRules.expr) (lo hi : Int) (l : List A),
    CRules.derivable1 (indexed_seg CRules P lo hi l)
      (CRules.coq_prop (Zlength l = hi - lo)) := @store_array_rec_Zlength

def signature_store_array_rec_nil :
    ∀ (CRules : SeparationLogicSig) (A : Type)
    (P : Int -> A -> CRules.expr) (lo : Int) (l : List A),
    CRules.derivable1 (indexed_seg CRules P lo lo l)
      (CRules.andp (CRules.coq_prop (l = [])) CRules.emp) := @store_array_rec_nil

def signature_store_array_rec_valid :
    ∀ (CRules : SeparationLogicSig) (A : Type)
    (P : Int -> A -> CRules.expr) (lo hi : Int) (l : List A),
    CRules.derivable1 (indexed_seg CRules P lo hi l)
      (CRules.coq_prop (lo <= hi)) := @store_array_rec_valid

def signature_store_array_length :
    ∀ (CRules : SeparationLogicSig) (A : Type)
    (P : Int -> A -> CRules.expr) (n : Int) (l : List A),
    CRules.derivable1 (indexed_full CRules P n l)
      (CRules.coq_prop (Int.ofNat l.length = n)) := @store_array_length

def signature_store_array_Zlength :
    ∀ (CRules : SeparationLogicSig) (A : Type)
    (P : Int -> A -> CRules.expr) (n : Int) (l : List A),
    CRules.derivable1 (indexed_full CRules P n l)
      (CRules.coq_prop (Zlength l = n)) := @store_array_Zlength

def signature_store_array_valid :
    ∀ (CRules : SeparationLogicSig) (A : Type)
    (P : Int -> A -> CRules.expr) (n : Int) (l : List A),
    CRules.derivable1 (indexed_full CRules P n l)
      (CRules.coq_prop (0 <= n)) := @store_array_valid

def signature_store_array_missing_i_rec_length :
    ∀ (CRules : SeparationLogicSig) (A : Type)
    (P : Int -> A -> CRules.expr)
    (i lo hi : Int) (l : List A),
    CRules.derivable1 (indexed_missing_i CRules P i lo hi l)
      (CRules.coq_prop (Int.ofNat l.length = hi - lo)) := @store_array_missing_i_rec_length

def signature_store_array_missing_i_rec_Zlength :
    ∀ (CRules : SeparationLogicSig) (A : Type)
    (P : Int -> A -> CRules.expr)
    (i lo hi : Int) (l : List A),
    CRules.derivable1 (indexed_missing_i CRules P i lo hi l)
      (CRules.coq_prop (Zlength l = hi - lo)) := @store_array_missing_i_rec_Zlength

def signature_store_array_missing_i_rec_valid :
    ∀ (CRules : SeparationLogicSig) (A : Type)
    (P : Int -> A -> CRules.expr)
    (i lo hi : Int) (l : List A),
    CRules.derivable1 (indexed_missing_i CRules P i lo hi l)
      (CRules.coq_prop (lo <= hi)) := @store_array_missing_i_rec_valid

def signature_store_array_missing_i_valid :
    ∀ (CRules : SeparationLogicSig) (A : Type)
    (P : Int -> A -> CRules.expr)
    (i n : Int) (l : List A),
    CRules.derivable1 (indexed_missing_i CRules P i 0 n l)
      (CRules.coq_prop (0 <= n)) := @store_array_missing_i_valid

def signature_store_array_rec_split_to_missing_i :
    ∀ (CRules : SeparationLogicSig) (A : Type)
    (P : Int -> A -> CRules.expr)
    (lo n m : Int) (l : List A) (a : A) (h : lo <= n ∧ n < m),
    CRules.derivable1 (indexed_seg CRules P lo m l)
      (CRules.sepcon (P n (Znth (n - lo) l a))
        (indexed_missing_i CRules P n lo m l)) := @store_array_rec_split_to_missing_i

def signature_store_array_split_to_missing_i :
    ∀ (CRules : SeparationLogicSig) (A : Type)
    (P : Int -> A -> CRules.expr)
    (n m : Int) (l : List A) (a : A) (h : 0 <= n ∧ n < m),
    CRules.derivable1 (indexed_full CRules P m l)
      (CRules.sepcon (P n (Znth n l a))
        (indexed_missing_i CRules P n 0 m l)) := @store_array_split_to_missing_i

def signature_store_array_missing_i_merge_to_rec :
    ∀ (CRules : SeparationLogicSig) (A : Type)
    (P : Int -> A -> CRules.expr)
    (lo n m : Int) (a : A) (l : List A) (h : lo <= n ∧ n < m),
    CRules.derivable1
      (CRules.sepcon (P n a)
        (indexed_missing_i CRules P n lo m l))
      (indexed_seg CRules P lo m (replace_Znth (n - lo) a l)) := @store_array_missing_i_merge_to_rec

def signature_store_array_missing_i_merge_to_array :
    ∀ (CRules : SeparationLogicSig) (A : Type)
    (P : Int -> A -> CRules.expr)
    (n m : Int) (a : A) (l : List A) (h : 0 <= n ∧ n < m),
    CRules.derivable1
      (CRules.sepcon (P n a)
        (indexed_missing_i CRules P n 0 m l))
      (indexed_full CRules P m (replace_Znth n a l)) := @store_array_missing_i_merge_to_array

-- A pure relation on an integer index and a string, not a memory cell.
-- Negative indices intentionally show that no address or alignment conditions
-- were smuggled into the general split/replace interface.
private def wordAt (R : SeparationLogicSig) (i : Int) (word : String) : R.expr :=
  R.coq_prop (i ≤ Int.ofNat word.length)

theorem arbitrary_predicate_split (R : SeparationLogicSig) (l : List String) :
    R.derivable1 (indexed_seg R (wordAt R) (-4) 3 l)
      (R.sepcon (wordAt R (-2) (Znth 2 l ""))
        (indexed_missing_i R (wordAt R) (-2) (-4) 3 l)) := by
  exact store_array_rec_split_to_missing_i R String (wordAt R)
    (-4) (-2) 3 l "" (by omega)

theorem arbitrary_predicate_replace_merge (R : SeparationLogicSig) (l : List String) :
    R.derivable1
      (R.sepcon (wordAt R (-2) "new")
        (indexed_missing_i R (wordAt R) (-2) (-4) 3 l))
      (indexed_seg R (wordAt R) (-4) 3 (replace_Znth 2 "new" l)) := by
  exact store_array_missing_i_merge_to_rec R String (wordAt R)
    (-4) (-2) 3 "new" l (by omega)

end GeneralIndexedContracts

namespace ElementCellContracts

open SimpleC.SL.CommonAssertion.DerivedPredSig

def exactAddressInterface {Arch : CArchSig} {Endian : CEndianSig}
    {R : SeparationLogicSig} {D : DerivedPredSig Arch Endian R}
    {S : StoreLibSig Arch Endian R D}
    (A : Type) (size : Int)
    (cell : Int → A → R.expr) (undef : Int → R.expr)
    (forget : ∀ p a, R.derivable1 (cell p a) (undef p))
    (align : ∀ p a, R.derivable1 (cell p a) (store_align_n Arch R size))
    (undefAlign : ∀ p, R.derivable1 (undef p) (store_align_n Arch R size)) :
    ELEMENT_CELL Arch Endian R D S :=
  ⟨A, size, cell, undef, forget, align, undefAlign⟩

def atShift {Arch : CArchSig} {Endian : CEndianSig}
    {R : SeparationLogicSig} {D : DerivedPredSig Arch Endian R}
    {S : StoreLibSig Arch Endian R D} (EC : ELEMENT_CELL Arch Endian R D S) :
    ∀ base n i a, R.logic_equiv
      (ArrayLib.at_ EC (base + n * EC.sizeA) i a)
      (ArrayLib.at_ EC base (n + i) a) := ArrayLib.at_shift EC

def undefAtShift {Arch : CArchSig} {Endian : CEndianSig}
    {R : SeparationLogicSig} {D : DerivedPredSig Arch Endian R}
    {S : StoreLibSig Arch Endian R D} (EC : ELEMENT_CELL Arch Endian R D S) :
    ∀ base n i, R.logic_equiv
      (ArrayLib.undef_at EC (base + n * EC.sizeA) i)
      (ArrayLib.undef_at EC base (n + i)) := ArrayLib.undef_at_shift EC

end ElementCellContracts

section

variable {CRules : SeparationLogicSig}
variable {DePredSig : DerivedPredSigCompat.Sig CRules}
variable {SLibSig : StoreLibSigCompat CRules DePredSig}
variable (ES : ELEMENT_CELL Arch32 BigEndian CRules DePredSig SLibSig)

open ArrayLib

local instance : SacContext where
  CRules := CRules

#check ArrayLib.full ES
#check ArrayLib.seg ES
#check ArrayLib.mixed_full ES

-- Every source `ArraySimplify` branch is exercised independently.
example (x lo hi : Int) :
    CRules.logic_equiv (seg ES x lo hi [])
      (CRules.andp (CRules.coq_prop (hi = lo)) CRules.emp) := by
  ArraySimplify
  exact CRules.toContext.logic_equiv_refl _

example (x lo hi : Int) :
    CRules.logic_equiv (mixed_seg ES x lo hi [])
      (CRules.andp (CRules.coq_prop (hi = lo)) CRules.emp) := by
  ArraySimplify
  exact CRules.toContext.logic_equiv_refl _

example (x lo : Int) : CRules.logic_equiv (undef_seg ES x lo lo) CRules.emp := by
  ArraySimplify
  exact CRules.toContext.logic_equiv_refl _

example (x lo : Int) : CRules.logic_equiv (seg_shape ES x lo lo) CRules.emp := by
  ArraySimplify
  exact CRules.toContext.logic_equiv_refl _

example (x lo hi : Int) (a : ES.A) (l : List ES.A) :
    CRules.logic_equiv (seg ES x lo hi (a :: l))
      (CRules.sepcon ((at_ ES) x lo a) (seg ES x (lo + 1) hi l)) := by
  ArraySimplify
  exact CRules.toContext.logic_equiv_refl _

example (x lo hi : Int) (a : Option ES.A) (l : List (Option ES.A)) :
    CRules.logic_equiv (mixed_seg ES x lo hi (a :: l))
      (CRules.sepcon (mixed_at ES x lo a)
        (mixed_seg ES x (lo + 1) hi l)) := by
  ArraySimplify
  exact CRules.toContext.logic_equiv_refl _

example (x i lo hi : Int) :
    CRules.logic_equiv (missing_i ES x i lo hi []) (CRules.coq_prop False) := by
  ArraySimplify
  exact CRules.toContext.logic_equiv_refl _

example (x i lo hi : Int) :
    CRules.logic_equiv (mixed_missing_i ES x i lo hi [])
      (CRules.coq_prop False) := by
  ArraySimplify
  exact CRules.toContext.logic_equiv_refl _

example (x i lo : Int) :
    CRules.derivable1 (undef_missing_i ES x i lo lo) (CRules.coq_prop False) := by
  ArraySimplify
  exact CRules.toContext.derivable1_refl _

example (x i lo : Int) :
    CRules.logic_equiv (missing_i_shape ES x i lo lo) (CRules.coq_prop False) := by
  ArraySimplify
  exact CRules.toContext.logic_equiv_refl _

example (x i lo hi : Int) (a : ES.A) (l : List ES.A) :
    CRules.logic_equiv (missing_i ES x i lo hi (a :: l))
      (CRules.orp
        (CRules.andp (CRules.coq_prop (i = lo)) (seg ES x (lo + 1) hi l))
        (CRules.andp (CRules.coq_prop (i > lo))
          (CRules.sepcon ((at_ ES) x lo a)
            (missing_i ES x i (lo + 1) hi l)))) := by
  ArraySimplify
  exact CRules.toContext.logic_equiv_refl _

example (x i lo hi : Int) (a : Option ES.A) (l : List (Option ES.A)) :
    CRules.logic_equiv (mixed_missing_i ES x i lo hi (a :: l))
      (CRules.orp
        (CRules.andp (CRules.coq_prop (i = lo))
          (mixed_seg ES x (lo + 1) hi l))
        (CRules.andp (CRules.coq_prop (i > lo))
          (CRules.sepcon (mixed_at ES x lo a)
            (mixed_missing_i ES x i (lo + 1) hi l)))) := by
  ArraySimplify
  exact CRules.toContext.logic_equiv_refl _

example (x n : Int) :
    CRules.logic_equiv (full ES x n [])
      (CRules.andp (CRules.coq_prop (n = 0)) CRules.emp) := by
  ArraySimplify
  exact CRules.toContext.logic_equiv_refl _

example (x n : Int) :
    CRules.logic_equiv (mixed_full ES x n [])
      (CRules.andp (CRules.coq_prop (n = 0)) CRules.emp) := by
  ArraySimplify
  exact CRules.toContext.logic_equiv_refl _

example (x : Int) : CRules.logic_equiv (undef_full ES x 0) CRules.emp := by
  ArraySimplify
  exact CRules.toContext.logic_equiv_refl _

example (x : Int) : CRules.logic_equiv (full_shape ES x 0) CRules.emp := by
  ArraySimplify
  exact CRules.toContext.logic_equiv_refl _

-- `entailer!` has the same conservative empty-resource cleanup: it rewrites
-- already-empty array resources, but does not infer emptiness or unfold conses.
example (x n : Int) (h : n = 0) :
    CRules.derivable1 CRules.emp (full ES x n []) := by
  entailer!

example (x lo : Int) :
    CRules.derivable1 CRules.emp (undef_seg ES x lo lo) := by
  entailer!

example (x : Int) :
    CRules.derivable1 CRules.emp (undef_full ES x 0) := by
  entailer!

example (x : Int) :
    CRules.derivable1 CRules.emp (full_shape ES x 0) := by
  entailer!

example (x n : Int) :
    CRules.derivable1 (full ES x n [])
      (CRules.andp (CRules.coq_prop (n = 0)) CRules.emp) := by
  entailer!

set_option linter.unusedVariables false in
set_option linter.unreachableTactic false in
example (x n : Int) (a : ES.A) (l : List ES.A) : True := by
  fail_if_success
    have _h : CRules.derivable1 CRules.emp (full ES x n (a :: l)) := by
      entailer!
    exact True.intro
  trivial

set_option linter.unusedVariables false in
set_option linter.unreachableTactic false in
example (x n : Int) (l : List ES.A) (_hlen : AUXLib.Zlength l = 0) : True := by
  fail_if_success
    have _h : CRules.derivable1 CRules.emp (full ES x n l) := by
      entailer!
    exact True.intro
  trivial

set_option linter.unusedVariables false in
set_option linter.unreachableTactic false in
example (x n : Int) (_hn : n = 0) : True := by
  fail_if_success
    have _h : CRules.derivable1 CRules.emp (undef_full ES x n) := by
      entailer!
    exact True.intro
  trivial

example (x n : Int) (a : ES.A) (l : List ES.A) :
    CRules.logic_equiv (full ES x n (a :: l))
      (CRules.sepcon (ES.cell x a) (seg ES x 1 n l)) := by
  ArraySimplify
  exact CRules.toContext.logic_equiv_refl _

example (x n : Int) (a : Option ES.A) (l : List (Option ES.A)) :
    CRules.logic_equiv (mixed_full ES x n (a :: l))
      (CRules.sepcon (mixed_at ES x 0 a) (mixed_seg ES x 1 n l)) := by
  ArraySimplify
  exact CRules.toContext.logic_equiv_refl _

example (x n : Int) (h : n >= 0) :
    CRules.logic_equiv (undef_full ES x (n + 1))
      (CRules.sepcon (ES.undef_cell x) (undef_seg ES x 1 (n + 1))) := by
  ArraySimplify
  · exact CRules.toContext.logic_equiv_refl _
  · exact h

example (x n : Int) (h : n >= 0) :
    CRules.logic_equiv (full_shape ES x (n + 1))
      (CRules.exp ES.A fun a =>
        CRules.sepcon (ES.cell x a) (seg_shape ES x 1 (n + 1))) := by
  ArraySimplify
  · exact CRules.toContext.logic_equiv_refl _
  · exact h

-- Repetition normalizes nested forms, including overlapping branch families.
example (x n : Int) (a b : ES.A) :
    CRules.logic_equiv (full ES x n [a, b])
      (CRules.sepcon (ES.cell x a)
        (CRules.sepcon (ES.cell (x + 1 * ES.sizeA) b)
          (CRules.andp (CRules.coq_prop (n = 2)) CRules.emp))) := by
  ArraySimplify
  exact CRules.toContext.logic_equiv_refl _

example (x lo hi : Int) :
    CRules.logic_equiv
      (CRules.sepcon (seg ES x lo hi []) (mixed_seg ES x lo hi []))
      (CRules.sepcon
        (CRules.andp (CRules.coq_prop (hi = lo)) CRules.emp)
        (CRules.andp (CRules.coq_prop (hi = lo)) CRules.emp)) := by
  ArraySimplify
  exact CRules.toContext.logic_equiv_refl _

-- The source tactic is a successful no-op when no array form is present.
example : True := by
  ArraySimplify
  trivial

end

end ArrayLibCoreTests

-- Check every core proof, including private recursive helpers, rather than
-- treating a stable public type fingerprint as evidence of proved bodies.
open Lean Elab Command in
run_cmd do
  let roots := #[`SimpleC.SL.ArrayLibCore, `SimpleC.SL.Array2LibCore,
    `SimpleC.SL.Array3LibCore, `SimpleC.SL.PtrArray2LibCore]
  let env ← getEnv
  for root in roots do
    unless env.constants.toList.any (fun (name, _) =>
        root.isPrefixOf (privateToUserName name)) do
      throwError "array core proof audit is missing namespace {root}"
  let mut count := 0
  let mut testCount := 0
  for (name, info) in env.constants.toList do
    let publicName := privateToUserName name
    let isProduction := roots.any (fun root => root.isPrefixOf publicName)
    let isTest := (`ArrayLibCoreTests).isPrefixOf publicName
    if isProduction || isTest then
      if isProduction then
        count := count + 1
      if isTest then
        testCount := testCount + 1
      match info with
      | .axiomInfo _ => throwError "array core source/test axiom: {name}"
      | _ => pure ()
      for ax in (← collectAxioms name) do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} depends on unexpected axiom {ax}"
  unless count > 0 do
    throwError "array core proof audit found no declarations"
  logInfo m!"Array core proof audit: {count} production and {testCount} test declarations without source axioms or sorryAx"
