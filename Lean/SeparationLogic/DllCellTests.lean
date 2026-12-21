import SimpleC.SL.PredModule.DllCell
import Lean.PrivateName
import Lean.Util.CollectAxioms

open SimpleC.SL.PredModule
open SimpleC.SL.PredModule.DllCellPredSig
open SimpleC.SL.CArch
open SimpleC.SL.CommonAssertion
open Unifysl.LogicGenerator.demo932
open Lean Elab Command

namespace DllCellTests

def signature_cell : Facade.Context.{0,0} → Type 1 := DllCellSig

def signature_elem_type :
    {R : Facade.Context.{0,0}} → DllCellSig R → Type := @DllCellSig.elem_type

def signature_store_data :
    {R : Facade.Context.{0,0}} → (Cell : DllCellSig R) →
    Int → Cell.elem_type → R.expr := @DllCellSig.store_data

def signature_store_next :
    {R : Facade.Context.{0,0}} → (Cell : DllCellSig R) →
    Int → Int → R.expr := @DllCellSig.store_next

def signature_store_prev :
    {R : Facade.Context.{0,0}} → (Cell : DllCellSig R) →
    Int → Int → R.expr := @DllCellSig.store_prev

def signature_store_queue_head :
    {R : Facade.Context.{0,0}} → (Cell : DllCellSig R) →
    Int → Int → R.expr := @DllCellSig.store_queue_head

def signature_store_queue_tail :
    {R : Facade.Context.{0,0}} → (Cell : DllCellSig R) →
    Int → Int → R.expr := @DllCellSig.store_queue_tail

def signature_data_addr : DllFieldAddrSig → Int → Int := @DllFieldAddrSig.data_addr

def signature_next_addr : DllFieldAddrSig → Int → Int := @DllFieldAddrSig.next_addr

def signature_prev_addr : DllFieldAddrSig → Int → Int := @DllFieldAddrSig.prev_addr

def signature_queue_head_addr : DllFieldAddrSig → Int → Int := @DllFieldAddrSig.queue_head_addr

def signature_queue_tail_addr : DllFieldAddrSig → Int → Int := @DllFieldAddrSig.queue_tail_addr

def signature_fields : Type := DllFieldAddrSig

def signature_intptr :
    (Arch : CArchSig) → (Endian : CEndianSig) → (Rules : CStoreRulesSig Arch Endian) →
    DllFieldAddrSig → DllCellSig Rules.toContext := @DllIntPtrCell

def signature_dlistrep :
    {R : Facade.Context.{0,0}} → (Cell : DllCellSig R) →
    Int → Int → List Cell.elem_type → R.expr := @dlistrep

def signature_dllseg :
    {R : Facade.Context.{0,0}} → (Cell : DllCellSig R) →
    Int → Int → Int → Int → List Cell.elem_type → R.expr := @dllseg

def signature_store_queue :
    {R : Facade.Context.{0,0}} → (Cell : DllCellSig R) →
    Int → List Cell.elem_type → R.expr := @store_queue

theorem signature_dllseg_len1 :
    {R : Facade.Context.{0,0}} → (Cell : DllCellSig R) →
    ∀ (x px nx : Int) (a : Cell.elem_type) (hx : x ≠ 0),
    R.derivable1
      (R.sepcon (R.sepcon (Cell.store_data x a) (Cell.store_next x nx)) (Cell.store_prev x px))
      (dllseg Cell x nx px x [a]) := @DllCellPredSig.dllseg_len1

theorem signature_dllseg_dllseg :
    {R : Facade.Context.{0,0}} → (Cell : DllCellSig R) →
    ∀ (x y z px py pz : Int) (l1 l2 : List Cell.elem_type),
    R.derivable1
      (R.sepcon (dllseg Cell x y px py l1)
        (dllseg Cell y z py pz l2))
      (dllseg Cell x z px pz (l1 ++ l2)) := @DllCellPredSig.dllseg_dllseg

theorem signature_dllseg_head_zero :
    {R : Facade.Context.{0,0}} → (Cell : DllCellSig R) →
    ∀ (x y px py : Int) (l : List Cell.elem_type) (hx : x = 0),
    R.derivable1 (dllseg Cell x y px py l)
      (R.andp (R.coq_prop (y = 0)) (R.andp (R.coq_prop (px = py))
        (R.andp (R.coq_prop (l = [])) R.emp))) := @DllCellPredSig.dllseg_head_zero

theorem signature_dllseg_head_neq :
    {R : Facade.Context.{0,0}} → (Cell : DllCellSig R) →
    ∀ (x y px py : Int) (l : List Cell.elem_type) (hxy : x ≠ y),
    R.derivable1 (dllseg Cell x y px py l)
      (R.exp Int fun z => R.exp Cell.elem_type fun a => R.exp (List Cell.elem_type) fun rest =>
        R.andp (R.coq_prop (l = a :: rest))
          (R.sepcon (R.sepcon (R.sepcon (Cell.store_data x a) (Cell.store_next x z))
            (Cell.store_prev x px))
            (dllseg Cell z y x py rest))) := @DllCellPredSig.dllseg_head_neq

theorem signature_dllseg_head_neq_destruct_tail_aux :
    {R : Facade.Context.{0,0}} → (Cell : DllCellSig R) →
    ∀ (x y px py : Int) (l : List Cell.elem_type),
    R.derivable1 (dllseg Cell x y px py l)
      (R.orp
        (R.andp (R.coq_prop (x = y)) (R.andp (R.coq_prop (px = py))
          (R.andp (R.coq_prop (l = [])) R.emp)))
        (R.exp Int fun z => R.exp (List Cell.elem_type) fun rest => R.exp Cell.elem_type fun a =>
          R.andp (R.coq_prop (py ≠ 0)) (R.andp (R.coq_prop (l = rest ++ [a]))
            (R.sepcon (R.sepcon (R.sepcon
              (dllseg Cell x py px z rest)
              (Cell.store_data py a)) (Cell.store_next py y)) (Cell.store_prev py z))))) := @DllCellPredSig.dllseg_head_neq_destruct_tail_aux

theorem signature_dllseg_head_neq_destruct_tail :
    {R : Facade.Context.{0,0}} → (Cell : DllCellSig R) →
    ∀ (x y px py : Int) (l : List Cell.elem_type)
    (hxy : x ≠ y),
    R.derivable1 (dllseg Cell x y px py l)
      (R.exp Int fun z => R.exp (List Cell.elem_type) fun rest => R.exp Cell.elem_type fun a =>
        R.andp (R.coq_prop (py ≠ 0)) (R.andp (R.coq_prop (l = rest ++ [a]))
          (R.sepcon (R.sepcon (R.sepcon
            (dllseg Cell x py px z rest)
            (Cell.store_data py a)) (Cell.store_next py y)) (Cell.store_prev py z)))) := @DllCellPredSig.dllseg_head_neq_destruct_tail

theorem signature_dllseg_head_neq_destruct_tail' :
    {R : Facade.Context.{0,0}} → (Cell : DllCellSig R) →
    ∀ (x y px py : Int) (l : List Cell.elem_type)
    (hpxpy : px ≠ py),
    R.derivable1 (dllseg Cell x y px py l)
      (R.exp Int fun z => R.exp (List Cell.elem_type) fun rest => R.exp Cell.elem_type fun a =>
        R.andp (R.coq_prop (py ≠ 0)) (R.andp (R.coq_prop (l = rest ++ [a]))
          (R.sepcon (R.sepcon (R.sepcon
            (dllseg Cell x py px z rest)
            (Cell.store_data py a)) (Cell.store_next py y)) (Cell.store_prev py z)))) := @DllCellPredSig.dllseg_head_neq_destruct_tail'

theorem signature_dll_zero :
    {R : Facade.Context.{0,0}} → (Cell : DllCellSig R) →
    ∀ (x prev : Int) (l : List Cell.elem_type) (hx : x = 0),
    R.derivable1 (dlistrep Cell x prev l)
      (R.andp (R.coq_prop (l = [])) R.emp) := @DllCellPredSig.dll_zero

theorem signature_dll_not_zero :
    {R : Facade.Context.{0,0}} → (Cell : DllCellSig R) →
    ∀ (x prev : Int) (l : List Cell.elem_type) (hx : x ≠ 0),
    R.derivable1 (dlistrep Cell x prev l)
      (R.exp Int fun y => R.exp Cell.elem_type fun a => R.exp (List Cell.elem_type) fun rest =>
        R.andp (R.coq_prop (l = a :: rest))
          (R.sepcon (R.sepcon (R.sepcon (Cell.store_data x a) (Cell.store_next x y))
            (Cell.store_prev x prev))
            (dlistrep Cell y x rest))) := @DllCellPredSig.dll_not_zero

theorem signature_dllseg_dlistrep :
    {R : Facade.Context.{0,0}} → (Cell : DllCellSig R) →
    ∀ (x y px py : Int) (l1 l2 : List Cell.elem_type),
    R.derivable1
      (R.sepcon (dllseg Cell x y px py l1)
        (dlistrep Cell y py l2))
      (dlistrep Cell x px (l1 ++ l2)) := @DllCellPredSig.dllseg_dlistrep

def signature_intptr_Cell :
    (Arch : CArchSig) → (Endian : CEndianSig) →
    (Rules : CStoreRulesSig Arch Endian) → (Fields : DllFieldAddrSig) →
    DllCellSig Rules.toContext := @DllPredSig.Cell

def signature_intptr_dlistrep :
    (Arch : CArchSig) → (Endian : CEndianSig) →
    (Rules : CStoreRulesSig Arch Endian) → (Fields : DllFieldAddrSig) →
    Int → Int → List Int → Rules.expr := @DllPredSig.dlistrep

def signature_intptr_dllseg :
    (Arch : CArchSig) → (Endian : CEndianSig) →
    (Rules : CStoreRulesSig Arch Endian) → (Fields : DllFieldAddrSig) →
    Int → Int → Int → Int → List Int → Rules.expr := @DllPredSig.dllseg

def signature_intptr_store_queue :
    (Arch : CArchSig) → (Endian : CEndianSig) →
    (Rules : CStoreRulesSig Arch Endian) → (Fields : DllFieldAddrSig) →
    Int → List Int → Rules.expr := @DllPredSig.store_queue

def signature_intptr_dllseg_len1 :
    (Arch : CArchSig) → (Endian : CEndianSig) →
    (Rules : CStoreRulesSig Arch Endian) → (Fields : DllFieldAddrSig) →
    ∀ (x px nx : Int) (a : Int) (hx : x ≠ 0),
    Rules.derivable1
      (Rules.sepcon (Rules.sepcon ((DllIntPtrCell Arch Endian Rules Fields).store_data x a) ((DllIntPtrCell Arch Endian Rules Fields).store_next x nx)) ((DllIntPtrCell Arch Endian Rules Fields).store_prev x px))
      (DllPredSig.dllseg Arch Endian Rules Fields x nx px x [a]) := @DllPredSig.dllseg_len1

def signature_intptr_dllseg_dllseg :
    (Arch : CArchSig) → (Endian : CEndianSig) →
    (Rules : CStoreRulesSig Arch Endian) → (Fields : DllFieldAddrSig) →
    ∀ (x y z px py pz : Int) (l1 l2 : List Int),
    Rules.derivable1
      (Rules.sepcon (DllPredSig.dllseg Arch Endian Rules Fields x y px py l1)
        (DllPredSig.dllseg Arch Endian Rules Fields y z py pz l2))
      (DllPredSig.dllseg Arch Endian Rules Fields x z px pz (l1 ++ l2)) := @DllPredSig.dllseg_dllseg

def signature_intptr_dllseg_head_zero :
    (Arch : CArchSig) → (Endian : CEndianSig) →
    (Rules : CStoreRulesSig Arch Endian) → (Fields : DllFieldAddrSig) →
    ∀ (x y px py : Int) (l : List Int) (hx : x = 0),
    Rules.derivable1 (DllPredSig.dllseg Arch Endian Rules Fields x y px py l)
      (Rules.andp (Rules.coq_prop (y = 0)) (Rules.andp (Rules.coq_prop (px = py))
        (Rules.andp (Rules.coq_prop (l = [])) Rules.emp))) := @DllPredSig.dllseg_head_zero

def signature_intptr_dllseg_head_neq :
    (Arch : CArchSig) → (Endian : CEndianSig) →
    (Rules : CStoreRulesSig Arch Endian) → (Fields : DllFieldAddrSig) →
    ∀ (x y px py : Int) (l : List Int) (hxy : x ≠ y),
    Rules.derivable1 (DllPredSig.dllseg Arch Endian Rules Fields x y px py l)
      (Rules.exp Int fun z => Rules.exp Int fun a => Rules.exp (List Int) fun rest =>
        Rules.andp (Rules.coq_prop (l = a :: rest))
          (Rules.sepcon (Rules.sepcon (Rules.sepcon ((DllIntPtrCell Arch Endian Rules Fields).store_data x a) ((DllIntPtrCell Arch Endian Rules Fields).store_next x z))
            ((DllIntPtrCell Arch Endian Rules Fields).store_prev x px))
            (DllPredSig.dllseg Arch Endian Rules Fields z y x py rest))) := @DllPredSig.dllseg_head_neq

def signature_intptr_dllseg_head_neq_destruct_tail_aux :
    (Arch : CArchSig) → (Endian : CEndianSig) →
    (Rules : CStoreRulesSig Arch Endian) → (Fields : DllFieldAddrSig) →
    ∀ (x y px py : Int) (l : List Int),
    Rules.derivable1 (DllPredSig.dllseg Arch Endian Rules Fields x y px py l)
      (Rules.orp
        (Rules.andp (Rules.coq_prop (x = y)) (Rules.andp (Rules.coq_prop (px = py))
          (Rules.andp (Rules.coq_prop (l = [])) Rules.emp)))
        (Rules.exp Int fun z => Rules.exp (List Int) fun rest => Rules.exp Int fun a =>
          Rules.andp (Rules.coq_prop (py ≠ 0)) (Rules.andp (Rules.coq_prop (l = rest ++ [a]))
            (Rules.sepcon (Rules.sepcon (Rules.sepcon
              (DllPredSig.dllseg Arch Endian Rules Fields x py px z rest)
              ((DllIntPtrCell Arch Endian Rules Fields).store_data py a)) ((DllIntPtrCell Arch Endian Rules Fields).store_next py y)) ((DllIntPtrCell Arch Endian Rules Fields).store_prev py z))))) := @DllPredSig.dllseg_head_neq_destruct_tail_aux

def signature_intptr_dllseg_head_neq_destruct_tail :
    (Arch : CArchSig) → (Endian : CEndianSig) →
    (Rules : CStoreRulesSig Arch Endian) → (Fields : DllFieldAddrSig) →
    ∀ (x y px py : Int) (l : List Int)
    (hxy : x ≠ y),
    Rules.derivable1 (DllPredSig.dllseg Arch Endian Rules Fields x y px py l)
      (Rules.exp Int fun z => Rules.exp (List Int) fun rest => Rules.exp Int fun a =>
        Rules.andp (Rules.coq_prop (py ≠ 0)) (Rules.andp (Rules.coq_prop (l = rest ++ [a]))
          (Rules.sepcon (Rules.sepcon (Rules.sepcon
            (DllPredSig.dllseg Arch Endian Rules Fields x py px z rest)
            ((DllIntPtrCell Arch Endian Rules Fields).store_data py a)) ((DllIntPtrCell Arch Endian Rules Fields).store_next py y)) ((DllIntPtrCell Arch Endian Rules Fields).store_prev py z)))) := @DllPredSig.dllseg_head_neq_destruct_tail

def signature_intptr_dllseg_head_neq_destruct_tail' :
    (Arch : CArchSig) → (Endian : CEndianSig) →
    (Rules : CStoreRulesSig Arch Endian) → (Fields : DllFieldAddrSig) →
    ∀ (x y px py : Int) (l : List Int)
    (hpxpy : px ≠ py),
    Rules.derivable1 (DllPredSig.dllseg Arch Endian Rules Fields x y px py l)
      (Rules.exp Int fun z => Rules.exp (List Int) fun rest => Rules.exp Int fun a =>
        Rules.andp (Rules.coq_prop (py ≠ 0)) (Rules.andp (Rules.coq_prop (l = rest ++ [a]))
          (Rules.sepcon (Rules.sepcon (Rules.sepcon
            (DllPredSig.dllseg Arch Endian Rules Fields x py px z rest)
            ((DllIntPtrCell Arch Endian Rules Fields).store_data py a)) ((DllIntPtrCell Arch Endian Rules Fields).store_next py y)) ((DllIntPtrCell Arch Endian Rules Fields).store_prev py z)))) := @DllPredSig.dllseg_head_neq_destruct_tail'

def signature_intptr_dll_zero :
    (Arch : CArchSig) → (Endian : CEndianSig) →
    (Rules : CStoreRulesSig Arch Endian) → (Fields : DllFieldAddrSig) →
    ∀ (x prev : Int) (l : List Int) (hx : x = 0),
    Rules.derivable1 (DllPredSig.dlistrep Arch Endian Rules Fields x prev l)
      (Rules.andp (Rules.coq_prop (l = [])) Rules.emp) := @DllPredSig.dll_zero

def signature_intptr_dll_not_zero :
    (Arch : CArchSig) → (Endian : CEndianSig) →
    (Rules : CStoreRulesSig Arch Endian) → (Fields : DllFieldAddrSig) →
    ∀ (x prev : Int) (l : List Int) (hx : x ≠ 0),
    Rules.derivable1 (DllPredSig.dlistrep Arch Endian Rules Fields x prev l)
      (Rules.exp Int fun y => Rules.exp Int fun a => Rules.exp (List Int) fun rest =>
        Rules.andp (Rules.coq_prop (l = a :: rest))
          (Rules.sepcon (Rules.sepcon (Rules.sepcon ((DllIntPtrCell Arch Endian Rules Fields).store_data x a) ((DllIntPtrCell Arch Endian Rules Fields).store_next x y))
            ((DllIntPtrCell Arch Endian Rules Fields).store_prev x prev))
            (DllPredSig.dlistrep Arch Endian Rules Fields y x rest))) := @DllPredSig.dll_not_zero

def signature_intptr_dllseg_dlistrep :
    (Arch : CArchSig) → (Endian : CEndianSig) →
    (Rules : CStoreRulesSig Arch Endian) → (Fields : DllFieldAddrSig) →
    ∀ (x y px py : Int) (l1 l2 : List Int),
    Rules.derivable1
      (Rules.sepcon (DllPredSig.dllseg Arch Endian Rules Fields x y px py l1)
        (DllPredSig.dlistrep Arch Endian Rules Fields y py l2))
      (DllPredSig.dlistrep Arch Endian Rules Fields x px (l1 ++ l2)) := @DllPredSig.dllseg_dlistrep


-- Inhabited non-integer fixture. This is a logical cell implementation in the
-- small test model, not a production layout or a substitute CEnv.
private def stringCell : DllCellSig Facade.Smoke.Ctx where
  elem_type := String
  store_data := fun p a _ => p = 7 ∧ a = "payload"
  store_next := fun p q _ => p = 7 ∧ q = 0
  store_prev := fun p q _ => p = 7 ∧ q = 0
  store_queue_head := fun p h _ => p = 40 ∧ h = 7
  store_queue_tail := fun p t _ => p = 40 ∧ t = 7

theorem string_segment_inhabited :
    dllseg stringCell 7 0 0 7 ["payload"] PUnit.unit :=
  dllseg_len1 stringCell 7 0 0 "payload" (by decide) PUnit.unit
    ⟨PUnit.unit, PUnit.unit, True.intro,
      ⟨PUnit.unit, PUnit.unit, True.intro, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩,
      ⟨rfl, rfl⟩⟩

theorem string_queue_inhabited :
    store_queue stringCell 40 ["payload"] PUnit.unit :=
  ⟨7, 7, PUnit.unit, PUnit.unit, True.intro,
    ⟨PUnit.unit, PUnit.unit, True.intro, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩,
    string_segment_inhabited⟩

-- Deliberately distinct, user-supplied offsets catch hard-coded or swapped
-- field functions. They are test functions, not assumed C layout theorems.
private def offsetFields : DllFieldAddrSig where
  data_addr := fun p => p + 12
  next_addr := fun p => p + 24
  prev_addr := fun p => p + 40
  queue_head_addr := fun p => p + 8
  queue_tail_addr := fun p => p + 56

section OffsetAdapter

variable (Arch : CArchSig) (Endian : CEndianSig) (Rules : CStoreRulesSig Arch Endian)

theorem offset_data_store :
    (DllIntPtrCell Arch Endian Rules offsetFields).store_data =
      (fun p v => DerivedPredSig.store_int Arch Endian Rules (p + 12) v) := rfl

theorem offset_next_store :
    (DllIntPtrCell Arch Endian Rules offsetFields).store_next =
      (fun p v => DerivedPredSig.store_ptr Arch Endian Rules (p + 24) v) := rfl

theorem offset_prev_store :
    (DllIntPtrCell Arch Endian Rules offsetFields).store_prev =
      (fun p v => DerivedPredSig.store_ptr Arch Endian Rules (p + 40) v) := rfl

theorem offset_queue_head_store :
    (DllIntPtrCell Arch Endian Rules offsetFields).store_queue_head =
      (fun p v => DerivedPredSig.store_ptr Arch Endian Rules (p + 8) v) := rfl

theorem offset_queue_tail_store :
    (DllIntPtrCell Arch Endian Rules offsetFields).store_queue_tail =
      (fun p v => DerivedPredSig.store_ptr Arch Endian Rules (p + 56) v) := rfl

theorem offset_singleton (p px nx a : Int) (hp : p ≠ 0) :
    Rules.derivable1
      (Rules.sepcon
        (Rules.sepcon (DerivedPredSig.store_int Arch Endian Rules (p + 12) a)
          (DerivedPredSig.store_ptr Arch Endian Rules (p + 24) nx))
        (DerivedPredSig.store_ptr Arch Endian Rules (p + 40) px))
      (dllseg (DllIntPtrCell Arch Endian Rules offsetFields) p nx px p [a]) :=
  dllseg_len1 (DllIntPtrCell Arch Endian Rules offsetFields) p px nx a hp

end OffsetAdapter

end DllCellTests

run_cmd do
  let structureNames := #[``DllCellSig, ``DllFieldAddrSig]
  let definitionNames := #[``DllCellSig.elem_type,
    ``DllCellSig.store_data, ``DllCellSig.store_next, ``DllCellSig.store_prev, ``DllCellSig.store_queue_head, ``DllCellSig.store_queue_tail,
    ``DllFieldAddrSig.data_addr, ``DllFieldAddrSig.next_addr, ``DllFieldAddrSig.prev_addr, ``DllFieldAddrSig.queue_head_addr, ``DllFieldAddrSig.queue_tail_addr,
    ``DllIntPtrCell, ``DllCellPredSig.dlistrep, ``DllCellPredSig.dllseg,
    ``DllCellPredSig.store_queue]
  let theoremNames := #[
    ``DllCellPredSig.dllseg_len1,
    ``DllCellPredSig.dllseg_dllseg,
    ``DllCellPredSig.dllseg_head_zero,
    ``DllCellPredSig.dllseg_head_neq,
    ``DllCellPredSig.dllseg_head_neq_destruct_tail_aux,
    ``DllCellPredSig.dllseg_head_neq_destruct_tail,
    ``DllCellPredSig.dllseg_head_neq_destruct_tail',
    ``DllCellPredSig.dll_zero,
    ``DllCellPredSig.dll_not_zero,
    ``DllCellPredSig.dllseg_dlistrep]
  let definitionSignatures := #[
    ``DllCellTests.signature_cell,
    ``DllCellTests.signature_elem_type,
    ``DllCellTests.signature_store_data,
    ``DllCellTests.signature_store_next,
    ``DllCellTests.signature_store_prev,
    ``DllCellTests.signature_store_queue_head,
    ``DllCellTests.signature_store_queue_tail,
    ``DllCellTests.signature_fields,
    ``DllCellTests.signature_data_addr,
    ``DllCellTests.signature_next_addr,
    ``DllCellTests.signature_prev_addr,
    ``DllCellTests.signature_queue_head_addr,
    ``DllCellTests.signature_queue_tail_addr,
    ``DllCellTests.signature_intptr,
    ``DllCellTests.signature_dlistrep,
    ``DllCellTests.signature_dllseg,
    ``DllCellTests.signature_store_queue]
  let theoremSignatures := #[
    ``DllCellTests.signature_dllseg_len1,
    ``DllCellTests.signature_dllseg_dllseg,
    ``DllCellTests.signature_dllseg_head_zero,
    ``DllCellTests.signature_dllseg_head_neq,
    ``DllCellTests.signature_dllseg_head_neq_destruct_tail_aux,
    ``DllCellTests.signature_dllseg_head_neq_destruct_tail,
    ``DllCellTests.signature_dllseg_head_neq_destruct_tail',
    ``DllCellTests.signature_dll_zero,
    ``DllCellTests.signature_dll_not_zero,
    ``DllCellTests.signature_dllseg_dlistrep]
  let behaviorNames := #[
    ``DllCellTests.string_segment_inhabited,
    ``DllCellTests.string_queue_inhabited,
    ``DllCellTests.offset_data_store,
    ``DllCellTests.offset_next_store,
    ``DllCellTests.offset_prev_store,
    ``DllCellTests.offset_queue_head_store,
    ``DllCellTests.offset_queue_tail_store,
    ``DllCellTests.offset_singleton]
  let aliasNames := #[
    ``DllPredSig.Cell,
    ``DllPredSig.dlistrep,
    ``DllPredSig.dllseg,
    ``DllPredSig.store_queue,
    ``DllPredSig.dllseg_len1,
    ``DllPredSig.dllseg_dllseg,
    ``DllPredSig.dllseg_head_zero,
    ``DllPredSig.dllseg_head_neq,
    ``DllPredSig.dllseg_head_neq_destruct_tail_aux,
    ``DllPredSig.dllseg_head_neq_destruct_tail,
    ``DllPredSig.dllseg_head_neq_destruct_tail',
    ``DllPredSig.dll_zero,
    ``DllPredSig.dll_not_zero,
    ``DllPredSig.dllseg_dlistrep]
  let aliasSignatures := #[
    ``DllCellTests.signature_intptr_Cell,
    ``DllCellTests.signature_intptr_dlistrep,
    ``DllCellTests.signature_intptr_dllseg,
    ``DllCellTests.signature_intptr_store_queue,
    ``DllCellTests.signature_intptr_dllseg_len1,
    ``DllCellTests.signature_intptr_dllseg_dllseg,
    ``DllCellTests.signature_intptr_dllseg_head_zero,
    ``DllCellTests.signature_intptr_dllseg_head_neq,
    ``DllCellTests.signature_intptr_dllseg_head_neq_destruct_tail_aux,
    ``DllCellTests.signature_intptr_dllseg_head_neq_destruct_tail,
    ``DllCellTests.signature_intptr_dllseg_head_neq_destruct_tail',
    ``DllCellTests.signature_intptr_dll_zero,
    ``DllCellTests.signature_intptr_dll_not_zero,
    ``DllCellTests.signature_intptr_dllseg_dlistrep]
  let env ← getEnv
  unless aliasNames.size = 14 && aliasNames.toList.eraseDups.length = 14 &&
      aliasSignatures.size = 14 && aliasSignatures.toList.eraseDups.length = 14 do
    throwError "DLL IntPtr convenience manifest must contain all 14 distinct entries"
  unless structureNames.size = 2 && definitionNames.size = 15 &&
      theoremNames.size = 10 && theoremNames.toList.eraseDups.length = 10 &&
      definitionSignatures.size = 17 && definitionSignatures.toList.eraseDups.length = 17 &&
      theoremSignatures.size = 10 && theoremSignatures.toList.eraseDups.length = 10 &&
      behaviorNames.size = 8 && behaviorNames.toList.eraseDups.length = 8 do
    throwError "incomplete or duplicated DLL Cell manifest"
  for name in structureNames do
    match env.find? name with
    | some (.inductInfo _) => pure ()
    | _ => throwError "missing DLL Cell/field structure: {name}"
  for name in definitionNames ++ definitionSignatures ++ aliasNames ++ aliasSignatures do
    match env.find? name with
    | some (.defnInfo _) => pure ()
    | _ => throwError "missing DLL Cell definition/signature: {name}"
  for name in theoremNames ++ theoremSignatures ++ behaviorNames do
    match env.find? name with
    | some (.thmInfo _) => pure ()
    | _ => throwError "missing DLL Cell theorem/signature/behavior: {name}"
  let sourceRoots := #[`SimpleC.SL.PredModule.DllCellSig,
    `SimpleC.SL.PredModule.DllCellPredSig, `SimpleC.SL.PredModule.DllFieldAddrSig,
    `SimpleC.SL.PredModule.DllIntPtrCell, `SimpleC.SL.PredModule.DllPredSig]
  let mut sourceCount := 0
  let mut testCount := 0
  for (name, info) in env.constants.toList do
    let publicName := privateToUserName name
    let isSource := sourceRoots.any (fun root => root.isPrefixOf publicName)
    let isTest := (`DllCellTests).isPrefixOf publicName
    if isSource || isTest then
      if isSource then sourceCount := sourceCount + 1
      if isTest then testCount := testCount + 1
      match info with
      | .axiomInfo _ => throwError "DLL Cell source/test axiom: {name}"
      | _ => pure ()
      for ax in (← collectAxioms name) do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} depends on unexpected axiom {ax}"
  unless sourceCount ≥ 41 && testCount ≥ 51 do
    throwError "incomplete DLL Cell audit: source={sourceCount}, tests={testCount}"
  logInfo m!"DLL Cell: 17 definition/structure signatures, 10 theorem signatures, 14 IntPtr convenience signatures, 8 behavior roots; {sourceCount} source and {testCount} test/private declarations checked without source axioms or sorryAx"
