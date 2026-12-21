import SimpleC.SL.PredModule.DllPred
import SimpleC.SL.PredModule.PredRulesSig

namespace SimpleC.SL.PredModule

open SimpleC.SL.CArch
open SimpleC.SL.CommonAssertion
open Unifysl.LogicGenerator.demo932

structure DllCellSig (R : Facade.Context.{0, 0}) where
  elem_type : Type
  store_data : Int → elem_type → R.expr
  store_next : Int → Int → R.expr
  store_prev : Int → Int → R.expr
  store_queue_head : Int → Int → R.expr
  store_queue_tail : Int → Int → R.expr

namespace DllCellPredSig

variable {R : Facade.Context.{0, 0}} (Cell : DllCellSig R)

def dlistrep : Int → Int → List Cell.elem_type → R.expr :=
  GenericDllPredSig.generic_dlistrep R Cell.store_data Cell.store_next Cell.store_prev

def dllseg : Int → Int → Int → Int → List Cell.elem_type → R.expr :=
  GenericDllPredSig.generic_dllseg R Cell.store_data Cell.store_next Cell.store_prev

def store_queue : Int → List Cell.elem_type → R.expr :=
  GenericDllPredSig.generic_store_queue R Cell.store_data Cell.store_next Cell.store_prev
    Cell.store_queue_head Cell.store_queue_tail

theorem dllseg_len1 (x px nx : Int) (a : Cell.elem_type) (hx : x ≠ 0) :
    R.derivable1
      (R.sepcon (R.sepcon (Cell.store_data x a) (Cell.store_next x nx)) (Cell.store_prev x px))
      (dllseg Cell x nx px x [a]) :=
  GenericDllPredSig.generic_dllseg_len1 R Cell.store_data Cell.store_next Cell.store_prev x px nx a hx

theorem dllseg_dllseg (x y z px py pz : Int) (l1 l2 : List Cell.elem_type) :
    R.derivable1
      (R.sepcon (dllseg Cell x y px py l1)
        (dllseg Cell y z py pz l2))
      (dllseg Cell x z px pz (l1 ++ l2)) :=
  GenericDllPredSig.generic_dllseg_dllseg R Cell.store_data Cell.store_next Cell.store_prev x y z px py pz l1 l2

theorem dllseg_head_zero (x y px py : Int) (l : List Cell.elem_type) (hx : x = 0) :
    R.derivable1 (dllseg Cell x y px py l)
      (R.andp (R.coq_prop (y = 0)) (R.andp (R.coq_prop (px = py))
        (R.andp (R.coq_prop (l = [])) R.emp))) :=
  GenericDllPredSig.generic_dllseg_head_zero R Cell.store_data Cell.store_next Cell.store_prev x y px py l hx

theorem dllseg_head_neq (x y px py : Int) (l : List Cell.elem_type) (hxy : x ≠ y) :
    R.derivable1 (dllseg Cell x y px py l)
      (R.exp Int fun z => R.exp Cell.elem_type fun a => R.exp (List Cell.elem_type) fun rest =>
        R.andp (R.coq_prop (l = a :: rest))
          (R.sepcon (R.sepcon (R.sepcon (Cell.store_data x a) (Cell.store_next x z))
            (Cell.store_prev x px))
            (dllseg Cell z y x py rest))) :=
  GenericDllPredSig.generic_dllseg_head_neq R Cell.store_data Cell.store_next Cell.store_prev x y px py l hxy

theorem dllseg_head_neq_destruct_tail_aux (x y px py : Int) (l : List Cell.elem_type) :
    R.derivable1 (dllseg Cell x y px py l)
      (R.orp
        (R.andp (R.coq_prop (x = y)) (R.andp (R.coq_prop (px = py))
          (R.andp (R.coq_prop (l = [])) R.emp)))
        (R.exp Int fun z => R.exp (List Cell.elem_type) fun rest => R.exp Cell.elem_type fun a =>
          R.andp (R.coq_prop (py ≠ 0)) (R.andp (R.coq_prop (l = rest ++ [a]))
            (R.sepcon (R.sepcon (R.sepcon
              (dllseg Cell x py px z rest)
              (Cell.store_data py a)) (Cell.store_next py y)) (Cell.store_prev py z))))) :=
  GenericDllPredSig.generic_dllseg_head_neq_destruct_tail_aux R Cell.store_data Cell.store_next Cell.store_prev x y px py l

theorem dllseg_head_neq_destruct_tail (x y px py : Int) (l : List Cell.elem_type)
    (hxy : x ≠ y) :
    R.derivable1 (dllseg Cell x y px py l)
      (R.exp Int fun z => R.exp (List Cell.elem_type) fun rest => R.exp Cell.elem_type fun a =>
        R.andp (R.coq_prop (py ≠ 0)) (R.andp (R.coq_prop (l = rest ++ [a]))
          (R.sepcon (R.sepcon (R.sepcon
            (dllseg Cell x py px z rest)
            (Cell.store_data py a)) (Cell.store_next py y)) (Cell.store_prev py z)))) :=
  GenericDllPredSig.generic_dllseg_head_neq_destruct_tail R Cell.store_data Cell.store_next Cell.store_prev x y px py l hxy

theorem dllseg_head_neq_destruct_tail' (x y px py : Int) (l : List Cell.elem_type)
    (hpxpy : px ≠ py) :
    R.derivable1 (dllseg Cell x y px py l)
      (R.exp Int fun z => R.exp (List Cell.elem_type) fun rest => R.exp Cell.elem_type fun a =>
        R.andp (R.coq_prop (py ≠ 0)) (R.andp (R.coq_prop (l = rest ++ [a]))
          (R.sepcon (R.sepcon (R.sepcon
            (dllseg Cell x py px z rest)
            (Cell.store_data py a)) (Cell.store_next py y)) (Cell.store_prev py z)))) :=
  GenericDllPredSig.generic_dllseg_head_neq_destruct_tail' R Cell.store_data Cell.store_next Cell.store_prev x y px py l hpxpy

theorem dll_zero (x prev : Int) (l : List Cell.elem_type) (hx : x = 0) :
    R.derivable1 (dlistrep Cell x prev l)
      (R.andp (R.coq_prop (l = [])) R.emp) :=
  GenericDllPredSig.generic_dll_zero R Cell.store_data Cell.store_next Cell.store_prev x prev l hx

theorem dll_not_zero (x prev : Int) (l : List Cell.elem_type) (hx : x ≠ 0) :
    R.derivable1 (dlistrep Cell x prev l)
      (R.exp Int fun y => R.exp Cell.elem_type fun a => R.exp (List Cell.elem_type) fun rest =>
        R.andp (R.coq_prop (l = a :: rest))
          (R.sepcon (R.sepcon (R.sepcon (Cell.store_data x a) (Cell.store_next x y))
            (Cell.store_prev x prev))
            (dlistrep Cell y x rest))) :=
  GenericDllPredSig.generic_dll_not_zero R Cell.store_data Cell.store_next Cell.store_prev x prev l hx

theorem dllseg_dlistrep (x y px py : Int) (l1 l2 : List Cell.elem_type) :
    R.derivable1
      (R.sepcon (dllseg Cell x y px py l1)
        (dlistrep Cell y py l2))
      (dlistrep Cell x px (l1 ++ l2)) :=
  GenericDllPredSig.generic_dllseg_dlistrep R Cell.store_data Cell.store_next Cell.store_prev x y px py l1 l2

end DllCellPredSig

-- These supplied functions are not a concrete layout or global CEnv instance.
structure DllFieldAddrSig where
  data_addr : Int → Int
  next_addr : Int → Int
  prev_addr : Int → Int
  queue_head_addr : Int → Int
  queue_tail_addr : Int → Int

def DllIntPtrCell (Arch : CArchSig) (Endian : CEndianSig)
    (Rules : CStoreRulesSig Arch Endian) (Fields : DllFieldAddrSig) :
    DllCellSig Rules.toContext where
  elem_type := Int
  store_data := fun x a => DerivedPredSig.store_int Arch Endian Rules (Fields.data_addr x) a
  store_next := fun x y => DerivedPredSig.store_ptr Arch Endian Rules (Fields.next_addr x) y
  store_prev := fun x p => DerivedPredSig.store_ptr Arch Endian Rules (Fields.prev_addr x) p
  store_queue_head := fun x h =>
    DerivedPredSig.store_ptr Arch Endian Rules (Fields.queue_head_addr x) h
  store_queue_tail := fun x t =>
    DerivedPredSig.store_ptr Arch Endian Rules (Fields.queue_tail_addr x) t

-- Source DllPredSig's Module Cell + Include: a parameterized convenience layer,
-- not a global concrete layout instance and not another set of proofs.
namespace DllPredSig

variable (Arch : CArchSig) (Endian : CEndianSig)
variable (Rules : CStoreRulesSig Arch Endian) (Fields : DllFieldAddrSig)

abbrev Cell : DllCellSig Rules.toContext := DllIntPtrCell Arch Endian Rules Fields

abbrev dlistrep := DllCellPredSig.dlistrep (Cell Arch Endian Rules Fields)

abbrev dllseg := DllCellPredSig.dllseg (Cell Arch Endian Rules Fields)

abbrev store_queue := DllCellPredSig.store_queue (Cell Arch Endian Rules Fields)

abbrev dllseg_len1 := DllCellPredSig.dllseg_len1 (Cell Arch Endian Rules Fields)

abbrev dllseg_dllseg := DllCellPredSig.dllseg_dllseg (Cell Arch Endian Rules Fields)

abbrev dllseg_head_zero := DllCellPredSig.dllseg_head_zero (Cell Arch Endian Rules Fields)

abbrev dllseg_head_neq := DllCellPredSig.dllseg_head_neq (Cell Arch Endian Rules Fields)

abbrev dllseg_head_neq_destruct_tail_aux := DllCellPredSig.dllseg_head_neq_destruct_tail_aux (Cell Arch Endian Rules Fields)

abbrev dllseg_head_neq_destruct_tail := DllCellPredSig.dllseg_head_neq_destruct_tail (Cell Arch Endian Rules Fields)

abbrev dllseg_head_neq_destruct_tail' := DllCellPredSig.dllseg_head_neq_destruct_tail' (Cell Arch Endian Rules Fields)

abbrev dll_zero := DllCellPredSig.dll_zero (Cell Arch Endian Rules Fields)

abbrev dll_not_zero := DllCellPredSig.dll_not_zero (Cell Arch Endian Rules Fields)

abbrev dllseg_dlistrep := DllCellPredSig.dllseg_dlistrep (Cell Arch Endian Rules Fields)

end DllPredSig

end SimpleC.SL.PredModule
