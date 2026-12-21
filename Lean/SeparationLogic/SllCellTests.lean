import SimpleC.SL.PredModule.SllCell
import Lean.PrivateName
import Lean.Util.CollectAxioms

open SimpleC.SL.Mem
open SimpleC.SL.CArch
open SimpleC.SL.CommonAssertion
open SimpleC.SL.PredModule
open SimpleC.SL.PredModule.SllPredSig
open Unifysl.LogicGenerator.demo932
open Lean Elab Command

namespace SllCellTests

def signature_cell_constructor : (R : Facade.Context.{0, 0}) → (A : Type) →
    (data : addr → A → R.expr) → (link : addr → addr → R.expr) →
    (link_addr : addr → addr) → (slot : addr → addr → R.expr) →
    (∀ x y, R.derivable1 (slot (link_addr x) y) (link x y)) → SllCellSig R :=
  @SllCellSig.mk

def signature_fields_constructor : (addr → addr) → (addr → addr) → SllFieldAddrSig :=
  @SllFieldAddrSig.mk

def signature_intptr : (Arch : CArchSig) → (Endian : CEndianSig) →
    (R : CStoreRulesSig Arch Endian) → SllFieldAddrSig → SllCellSig R.toContext :=
  @SllIntPtrCell

def signature_sll : (R : Facade.Context.{0, 0}) → (Cell : SllCellSig R) →
    addr → List Cell.elem_type → R.expr := @sll

def signature_sllseg : (R : Facade.Context.{0, 0}) → (Cell : SllCellSig R) →
    addr → addr → List Cell.elem_type → R.expr := @sllseg

def signature_sllbseg : (R : Facade.Context.{0, 0}) → (Cell : SllCellSig R) →
    addr → addr → List Cell.elem_type → R.expr := @sllbseg

def signature_zero : (R : Facade.Context.{0, 0}) → (Cell : SllCellSig R) →
    (x : addr) → (l : List Cell.elem_type) → x = 0 →
    R.derivable1 (sll Cell x l) (R.andp (R.coq_prop (l = [])) R.emp) := @sll_zero

def signature_not_zero : (R : Facade.Context.{0, 0}) → (Cell : SllCellSig R) →
    (x : addr) → (l : List Cell.elem_type) → x ≠ 0 →
    R.derivable1 (sll Cell x l)
      (R.exp addr fun y => R.exp Cell.elem_type fun a => R.exp (List Cell.elem_type) fun l0 =>
        R.andp (R.coq_prop (l = a :: l0))
          (R.sepcon (R.sepcon (Cell.store_data x a) (Cell.store_link x y)) (sll Cell y l0))) :=
  @sll_not_zero

def signature_not_zero_list : (R : Facade.Context.{0, 0}) → (Cell : SllCellSig R) →
    (x : addr) → (l : List Cell.elem_type) → x ≠ 0 →
    R.derivable1 (sll Cell x l) (R.coq_prop (l ≠ [])) := @sll_not_zero'

def signature_seg_len1 : (R : Facade.Context.{0, 0}) → (Cell : SllCellSig R) →
    (x : addr) → (a : Cell.elem_type) → (y : addr) → x ≠ 0 →
    R.derivable1 (R.sepcon (Cell.store_data x a) (Cell.store_link x y))
      (sllseg Cell x y [a]) := @sllseg_len1

def signature_seg_seg : (R : Facade.Context.{0, 0}) → (Cell : SllCellSig R) →
    (x y z : addr) → (l1 l2 : List Cell.elem_type) →
    R.derivable1 (R.sepcon (sllseg Cell x y l1) (sllseg Cell y z l2))
      (sllseg Cell x z (l1 ++ l2)) := @sllseg_sllseg

def signature_seg_sll : (R : Facade.Context.{0, 0}) → (Cell : SllCellSig R) →
    (x y : addr) → (l1 l2 : List Cell.elem_type) →
    R.derivable1 (R.sepcon (sllseg Cell x y l1) (sll Cell y l2))
      (sll Cell x (l1 ++ l2)) := @sllseg_sll

def signature_bseg_to_seg : (R : Facade.Context.{0, 0}) → (Cell : SllCellSig R) →
    (x y z : addr) → (l : List Cell.elem_type) →
    R.derivable1 (R.sepcon (sllbseg Cell x y l) (Cell.store_link_slot y z))
      (R.exp addr fun first => R.sepcon (Cell.store_link_slot x first) (sllseg Cell first z l)) :=
  @sllbseg_2_sllseg

def signature_bseg_len1 : (R : Facade.Context.{0, 0}) → (Cell : SllCellSig R) →
    (x y : addr) → (a : Cell.elem_type) → y ≠ 0 →
    R.derivable1 (R.sepcon (Cell.store_link_slot x y) (Cell.store_data y a))
      (sllbseg Cell x (Cell.link_addr y) [a]) := @sllbseg_len1

def signature_bseg_bseg : (R : Facade.Context.{0, 0}) → (Cell : SllCellSig R) →
    (x y z : addr) → (l1 l2 : List Cell.elem_type) →
    R.derivable1 (R.sepcon (sllbseg Cell x y l1) (sllbseg Cell y z l2))
      (sllbseg Cell x z (l1 ++ l2)) := @sllbseg_sllbseg

def signature_seg_zero : (R : Facade.Context.{0, 0}) → (Cell : SllCellSig R) →
    (x : addr) → (l : List Cell.elem_type) →
    R.derivable1 (sllseg Cell x 0 l) (sll Cell x l) := @sllseg_0_sll

def signature_intptr_cell : (Arch : CArchSig) → (Endian : CEndianSig) →
    (R : CStoreRulesSig Arch Endian) → SllFieldAddrSig → SllCellSig R.toContext :=
  @SllIntPtrPredSig.Cell

def signature_intptr_sll : (Arch : CArchSig) → (Endian : CEndianSig) →
    (R : CStoreRulesSig Arch Endian) → SllFieldAddrSig → addr → List Int → R.expr :=
  @SllIntPtrPredSig.sll

def signature_intptr_seg : (Arch : CArchSig) → (Endian : CEndianSig) →
    (R : CStoreRulesSig Arch Endian) → SllFieldAddrSig → addr → addr → List Int → R.expr :=
  @SllIntPtrPredSig.sllseg

def signature_intptr_bseg : (Arch : CArchSig) → (Endian : CEndianSig) →
    (R : CStoreRulesSig Arch Endian) → SllFieldAddrSig → addr → addr → List Int → R.expr :=
  @SllIntPtrPredSig.sllbseg

def signature_intptr_zero : (Arch : CArchSig) → (Endian : CEndianSig) →
    (R : CStoreRulesSig Arch Endian) → (Fields : SllFieldAddrSig) →
    (x : addr) → (l : List Int) → x = 0 →
    R.derivable1 (SllIntPtrPredSig.sll Arch Endian R Fields x l)
      (R.andp (R.coq_prop (l = [])) R.emp) := @SllIntPtrPredSig.sll_zero

def signature_intptr_not_zero : (Arch : CArchSig) → (Endian : CEndianSig) →
    (R : CStoreRulesSig Arch Endian) → (Fields : SllFieldAddrSig) →
    (x : addr) → (l : List Int) → x ≠ 0 →
    R.derivable1 (SllIntPtrPredSig.sll Arch Endian R Fields x l)
      (R.exp addr fun y => R.exp Int fun a => R.exp (List Int) fun l0 =>
        R.andp (R.coq_prop (l = a :: l0))
          (R.sepcon (R.sepcon
            (DerivedPredSig.store_int Arch Endian R (Fields.data_addr x) a)
            (DerivedPredSig.store_ptr Arch Endian R (Fields.next_addr x) y))
            (SllIntPtrPredSig.sll Arch Endian R Fields y l0))) := @SllIntPtrPredSig.sll_not_zero

def signature_intptr_not_zero_list : (Arch : CArchSig) → (Endian : CEndianSig) →
    (R : CStoreRulesSig Arch Endian) → (Fields : SllFieldAddrSig) →
    (x : addr) → (l : List Int) → x ≠ 0 →
    R.derivable1 (SllIntPtrPredSig.sll Arch Endian R Fields x l) (R.coq_prop (l ≠ [])) :=
  @SllIntPtrPredSig.sll_not_zero'

def signature_intptr_seg_len1 : (Arch : CArchSig) → (Endian : CEndianSig) →
    (R : CStoreRulesSig Arch Endian) → (Fields : SllFieldAddrSig) →
    (x : addr) → (a : Int) → (y : addr) → x ≠ 0 →
    R.derivable1
      (R.sepcon (DerivedPredSig.store_int Arch Endian R (Fields.data_addr x) a)
        (DerivedPredSig.store_ptr Arch Endian R (Fields.next_addr x) y))
      (SllIntPtrPredSig.sllseg Arch Endian R Fields x y [a]) := @SllIntPtrPredSig.sllseg_len1

def signature_intptr_seg_seg : (Arch : CArchSig) → (Endian : CEndianSig) →
    (R : CStoreRulesSig Arch Endian) → (Fields : SllFieldAddrSig) →
    (x y z : addr) → (l1 l2 : List Int) →
    R.derivable1 (R.sepcon (SllIntPtrPredSig.sllseg Arch Endian R Fields x y l1)
      (SllIntPtrPredSig.sllseg Arch Endian R Fields y z l2))
      (SllIntPtrPredSig.sllseg Arch Endian R Fields x z (l1 ++ l2)) := @SllIntPtrPredSig.sllseg_sllseg

def signature_intptr_seg_sll : (Arch : CArchSig) → (Endian : CEndianSig) →
    (R : CStoreRulesSig Arch Endian) → (Fields : SllFieldAddrSig) →
    (x y : addr) → (l1 l2 : List Int) →
    R.derivable1 (R.sepcon (SllIntPtrPredSig.sllseg Arch Endian R Fields x y l1)
      (SllIntPtrPredSig.sll Arch Endian R Fields y l2))
      (SllIntPtrPredSig.sll Arch Endian R Fields x (l1 ++ l2)) := @SllIntPtrPredSig.sllseg_sll

def signature_intptr_bseg_to_seg : (Arch : CArchSig) → (Endian : CEndianSig) →
    (R : CStoreRulesSig Arch Endian) → (Fields : SllFieldAddrSig) →
    (x y z : addr) → (l : List Int) →
    R.derivable1 (R.sepcon (SllIntPtrPredSig.sllbseg Arch Endian R Fields x y l)
      (DerivedPredSig.store_ptr Arch Endian R y z))
      (R.exp addr fun first => R.sepcon (DerivedPredSig.store_ptr Arch Endian R x first)
        (SllIntPtrPredSig.sllseg Arch Endian R Fields first z l)) := @SllIntPtrPredSig.sllbseg_2_sllseg

def signature_intptr_bseg_len1 : (Arch : CArchSig) → (Endian : CEndianSig) →
    (R : CStoreRulesSig Arch Endian) → (Fields : SllFieldAddrSig) →
    (x y : addr) → (a : Int) → y ≠ 0 →
    R.derivable1 (R.sepcon (DerivedPredSig.store_ptr Arch Endian R x y)
      (DerivedPredSig.store_int Arch Endian R (Fields.data_addr y) a))
      (SllIntPtrPredSig.sllbseg Arch Endian R Fields x (Fields.next_addr y) [a]) :=
  @SllIntPtrPredSig.sllbseg_len1

def signature_intptr_bseg_bseg : (Arch : CArchSig) → (Endian : CEndianSig) →
    (R : CStoreRulesSig Arch Endian) → (Fields : SllFieldAddrSig) →
    (x y z : addr) → (l1 l2 : List Int) →
    R.derivable1 (R.sepcon (SllIntPtrPredSig.sllbseg Arch Endian R Fields x y l1)
      (SllIntPtrPredSig.sllbseg Arch Endian R Fields y z l2))
      (SllIntPtrPredSig.sllbseg Arch Endian R Fields x z (l1 ++ l2)) := @SllIntPtrPredSig.sllbseg_sllbseg

def signature_intptr_seg_zero : (Arch : CArchSig) → (Endian : CEndianSig) →
    (R : CStoreRulesSig Arch Endian) → (Fields : SllFieldAddrSig) →
    (x : addr) → (l : List Int) →
    R.derivable1 (SllIntPtrPredSig.sllseg Arch Endian R Fields x 0 l)
      (SllIntPtrPredSig.sll Arch Endian R Fields x l) := @SllIntPtrPredSig.sllseg_0_sll

-- The slot store is deliberately stronger than the node-relative link store.
-- Conversion uses the Cell's proved entailment, not a definitional equality.
def stringCell (R : Facade.Context.{0, 0})
    (data : addr → String → R.expr) (pointer : addr → addr → R.expr)
    (link_addr : addr → addr) : SllCellSig R where
  elem_type := String
  store_data := data
  store_link := fun x y => pointer (link_addr x) y
  link_addr := link_addr
  store_link_slot := fun p y => R.andp (R.coq_prop (p ≠ 0)) (pointer p y)
  store_link_from_slot := fun _ _ _ h => h.2

theorem string_singleton (R : Facade.Context.{0, 0})
    (data : addr → String → R.expr) (pointer : addr → addr → R.expr)
    (link_addr : addr → addr) :
    R.derivable1 (R.sepcon (data 7 "payload") (pointer (link_addr 7) 0))
      (sll (stringCell R data pointer link_addr) 7 ["payload"]) :=
  R.derivable1_trans _ _ _
    (sllseg_len1 (stringCell R data pointer link_addr) 7 "payload" 0 (by decide))
    (sllseg_0_sll (stringCell R data pointer link_addr) 7 ["payload"])

theorem string_slot_conversion (R : Facade.Context.{0, 0})
    (data : addr → String → R.expr) (pointer : addr → addr → R.expr)
    (link_addr : addr → addr) (x y z : addr) :
    R.derivable1
      (R.sepcon (sllbseg (stringCell R data pointer link_addr) x y ["a", "b"])
        (R.andp (R.coq_prop (y ≠ 0)) (pointer y z)))
      (R.exp addr fun first => R.sepcon
        (R.andp (R.coq_prop (x ≠ 0)) (pointer x first))
        (sllseg (stringCell R data pointer link_addr) first z ["a", "b"])) :=
  sllbseg_2_sllseg (stringCell R data pointer link_addr) x y z ["a", "b"]

theorem string_heap_inhabited :
    sll (stringCell Facade.Smoke.Ctx
      (fun p s => Facade.Smoke.Ctx.coq_prop (p = 7 ∧ s = "payload"))
      (fun p q => Facade.Smoke.Ctx.coq_prop (p = 20 ∧ q = 0))
      (fun p => p + 13)) 7 ["payload"] PUnit.unit := by
  apply string_singleton Facade.Smoke.Ctx
  exact ⟨PUnit.unit, PUnit.unit, True.intro, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

theorem intptr_data_equation (Arch : CArchSig) (Endian : CEndianSig)
    (R : CStoreRulesSig Arch Endian) (Fields : SllFieldAddrSig) (x a : addr) :
    (SllIntPtrCell Arch Endian R Fields).store_data x a =
      DerivedPredSig.store_int Arch Endian R (Fields.data_addr x) a := rfl

theorem intptr_link64_equation (Endian : CEndianSig)
    (R : CStoreRulesSig Arch64 Endian) (Fields : SllFieldAddrSig) (x y : addr) :
    (SllIntPtrCell Arch64 Endian R Fields).store_link x y =
      R.andp (R.coq_prop
        (DerivedPredSig.valid_object Arch64 (Fields.next_addr x) 8 Arch64.ptr_align ∧
          DerivedPredSig.valid_ptr_value Arch64 y))
        (DerivedPredSig.store_bytes_Z Endian R (Fields.next_addr x) 8 y) := rfl

-- A polymorphic payload is stored behind the node's data pointer. The node
-- owns both that pointer cell and the external payload representation.
def polyCell (Arch : CArchSig) (Endian : CEndianSig)
    (R : CStoreRulesSig Arch Endian) (Fields : SllFieldAddrSig) {A : Type}
    (payloadStore : addr → A → R.expr) : SllCellSig R.toContext where
  elem_type := A
  store_data := fun node a => R.exp addr fun payload =>
    R.sepcon (DerivedPredSig.store_ptr Arch Endian R (Fields.data_addr node) payload)
      (payloadStore payload a)
  store_link := fun x y => DerivedPredSig.store_ptr Arch Endian R (Fields.next_addr x) y
  link_addr := Fields.next_addr
  store_link_slot := DerivedPredSig.store_ptr Arch Endian R
  store_link_from_slot := fun _ _ => R.toContext.derivable1_refl _

theorem poly_data_equation (Arch : CArchSig) (Endian : CEndianSig)
    (R : CStoreRulesSig Arch Endian) (Fields : SllFieldAddrSig) {A : Type}
    (payloadStore : addr → A → R.expr) (node : addr) (a : A) :
    (polyCell Arch Endian R Fields payloadStore).store_data node a =
      R.exp addr (fun payload => R.sepcon
        (DerivedPredSig.store_ptr Arch Endian R (Fields.data_addr node) payload)
        (payloadStore payload a)) := rfl

theorem poly_string_singleton (Arch : CArchSig) (Endian : CEndianSig)
    (R : CStoreRulesSig Arch Endian) (Fields : SllFieldAddrSig)
    (payloadStore : addr → String → R.expr) (node : addr) (hnode : node ≠ 0) :
    R.derivable1
      (R.sepcon
        (R.exp addr fun payload => R.sepcon
          (DerivedPredSig.store_ptr Arch Endian R (Fields.data_addr node) payload)
          (payloadStore payload "payload"))
        (DerivedPredSig.store_ptr Arch Endian R (Fields.next_addr node) 0))
      (sll (polyCell Arch Endian R Fields payloadStore) node ["payload"]) :=
  R.toContext.derivable1_trans _ _ _
    (sllseg_len1 (polyCell Arch Endian R Fields payloadStore) node "payload" 0 hnode)
    (sllseg_0_sll (polyCell Arch Endian R Fields payloadStore) node ["payload"])

end SllCellTests

run_cmd do
  let sourceDefinitions := #[``SllPredSig.sll, ``SllPredSig.sllseg,
    ``SllPredSig.sllbseg, ``SllIntPtrCell, ``SllIntPtrPredSig.Cell,
    ``SllIntPtrPredSig.sll, ``SllIntPtrPredSig.sllseg, ``SllIntPtrPredSig.sllbseg]
  let sourceTheorems := #[``SllPredSig.sll_zero, ``SllPredSig.sll_not_zero,
    ``SllPredSig.sll_not_zero', ``SllPredSig.sllseg_len1, ``SllPredSig.sllseg_sllseg,
    ``SllPredSig.sllseg_sll, ``SllPredSig.sllbseg_2_sllseg, ``SllPredSig.sllbseg_len1,
    ``SllPredSig.sllbseg_sllbseg, ``SllPredSig.sllseg_0_sll,
    ``SllIntPtrPredSig.sll_zero, ``SllIntPtrPredSig.sll_not_zero,
    ``SllIntPtrPredSig.sll_not_zero', ``SllIntPtrPredSig.sllseg_len1,
    ``SllIntPtrPredSig.sllseg_sllseg, ``SllIntPtrPredSig.sllseg_sll,
    ``SllIntPtrPredSig.sllbseg_2_sllseg, ``SllIntPtrPredSig.sllbseg_len1,
    ``SllIntPtrPredSig.sllbseg_sllbseg, ``SllIntPtrPredSig.sllseg_0_sll]
  let signatureNames := #[``SllCellTests.signature_cell_constructor,
    ``SllCellTests.signature_fields_constructor, ``SllCellTests.signature_intptr,
    ``SllCellTests.signature_sll, ``SllCellTests.signature_sllseg, ``SllCellTests.signature_sllbseg,
    ``SllCellTests.signature_zero, ``SllCellTests.signature_not_zero,
    ``SllCellTests.signature_not_zero_list, ``SllCellTests.signature_seg_len1,
    ``SllCellTests.signature_seg_seg, ``SllCellTests.signature_seg_sll,
    ``SllCellTests.signature_bseg_to_seg, ``SllCellTests.signature_bseg_len1,
    ``SllCellTests.signature_bseg_bseg, ``SllCellTests.signature_seg_zero,
    ``SllCellTests.signature_intptr_cell, ``SllCellTests.signature_intptr_sll,
    ``SllCellTests.signature_intptr_seg, ``SllCellTests.signature_intptr_bseg,
    ``SllCellTests.signature_intptr_zero, ``SllCellTests.signature_intptr_not_zero,
    ``SllCellTests.signature_intptr_not_zero_list, ``SllCellTests.signature_intptr_seg_len1,
    ``SllCellTests.signature_intptr_seg_seg, ``SllCellTests.signature_intptr_seg_sll,
    ``SllCellTests.signature_intptr_bseg_to_seg, ``SllCellTests.signature_intptr_bseg_len1,
    ``SllCellTests.signature_intptr_bseg_bseg, ``SllCellTests.signature_intptr_seg_zero]
  let behaviorNames := #[``SllCellTests.string_singleton, ``SllCellTests.string_slot_conversion,
    ``SllCellTests.string_heap_inhabited, ``SllCellTests.intptr_data_equation,
    ``SllCellTests.intptr_link64_equation, ``SllCellTests.poly_data_equation,
    ``SllCellTests.poly_string_singleton]
  let structureNames := #[``SllCellSig, ``SllFieldAddrSig]
  let env ← getEnv
  for name in structureNames do
    match env.find? name with
    | some (.inductInfo _) => pure ()
    | _ => throwError "missing SLL Cell/fields structure: {name}"
  for name in sourceDefinitions ++ signatureNames do
    match env.find? name with
    | some (.defnInfo _) => pure ()
    | _ => throwError "missing SLL Cell definition/signature: {name}"
  for name in sourceTheorems ++ behaviorNames do
    match env.find? name with
    | some (.thmInfo _) => pure ()
    | _ => throwError "missing SLL Cell theorem/behavior: {name}"
  let sourceRoots := sourceDefinitions ++ sourceTheorems ++ structureNames
  let mut sourceCount := 0
  let mut testCount := 0
  for (name, info) in env.constants.toList do
    let publicName := privateToUserName name
    let isSource := (`SimpleC.SL.PredModule.SllPredSig).isPrefixOf publicName ||
      (`SimpleC.SL.PredModule.SllIntPtrPredSig).isPrefixOf publicName ||
      sourceRoots.any (fun root => root.isPrefixOf publicName)
    let isTest := (`SllCellTests).isPrefixOf publicName
    if isSource || isTest then
      if isSource then sourceCount := sourceCount + 1
      if isTest then testCount := testCount + 1
      match info with
      | .axiomInfo _ => throwError "SLL Cell source/test axiom: {name}"
      | _ => pure ()
      for ax in (← collectAxioms name) do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} depends on unexpected axiom {ax}"
  unless sourceCount ≥ 30 && testCount ≥ 39 do
    throwError "incomplete SLL Cell audit: source={sourceCount}, tests={testCount}"
  logInfo m!"SLL Cell: 30 complete signatures, 20 forwarding theorems and 7 behavior roots; {sourceCount} source and {testCount} test/private declarations audited without new axioms or sorryAx"
