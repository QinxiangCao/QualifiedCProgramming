import SimpleC.SL.PredModule.SllPred
import SimpleC.SL.PredModule.PredRulesSig

namespace SimpleC.SL.PredModule

open SimpleC.SL.Mem
open SimpleC.SL.CArch
open SimpleC.SL.CommonAssertion
open Unifysl.LogicGenerator.demo932

structure SllCellSig (R : Facade.Context.{0, 0}) where
  elem_type : Type
  store_data : addr → elem_type → R.expr
  store_link : addr → addr → R.expr
  link_addr : addr → addr
  store_link_slot : addr → addr → R.expr
  store_link_from_slot : ∀ x y,
    R.derivable1 (store_link_slot (link_addr x) y) (store_link x y)

namespace SllPredSig

variable {R : Facade.Context.{0, 0}} (Cell : SllCellSig R)

def sll : addr → List Cell.elem_type → R.expr :=
  GenericSllPredSig.generic_sll R Cell.store_data Cell.store_link

def sllseg : addr → addr → List Cell.elem_type → R.expr :=
  GenericSllPredSig.generic_sllseg R Cell.store_data Cell.store_link

def sllbseg : addr → addr → List Cell.elem_type → R.expr :=
  GenericSllPredSig.generic_sllbseg R Cell.store_data Cell.store_link_slot Cell.link_addr

theorem sll_zero (x : addr) (l : List Cell.elem_type) (hx : x = 0) :
    R.derivable1 (sll Cell x l) (R.andp (R.coq_prop (l = [])) R.emp) :=
  GenericSllPredSig.generic_sll_zero R Cell.store_data Cell.store_link x l hx

theorem sll_not_zero (x : addr) (l : List Cell.elem_type) (hx : x ≠ 0) :
    R.derivable1 (sll Cell x l)
      (R.exp addr fun y => R.exp Cell.elem_type fun a => R.exp (List Cell.elem_type) fun l0 =>
        R.andp (R.coq_prop (l = a :: l0))
          (R.sepcon (R.sepcon (Cell.store_data x a) (Cell.store_link x y)) (sll Cell y l0))) :=
  GenericSllPredSig.generic_sll_not_zero R Cell.store_data Cell.store_link x l hx

theorem sll_not_zero' (x : addr) (l : List Cell.elem_type) (hx : x ≠ 0) :
    R.derivable1 (sll Cell x l) (R.coq_prop (l ≠ [])) :=
  GenericSllPredSig.generic_sll_not_zero' R Cell.store_data Cell.store_link x l hx

theorem sllseg_len1 (x : addr) (a : Cell.elem_type) (y : addr) (hx : x ≠ 0) :
    R.derivable1 (R.sepcon (Cell.store_data x a) (Cell.store_link x y))
      (sllseg Cell x y [a]) :=
  GenericSllPredSig.generic_sllseg_len1 R Cell.store_data Cell.store_link x a y hx

theorem sllseg_sllseg (x y z : addr) (l1 l2 : List Cell.elem_type) :
    R.derivable1 (R.sepcon (sllseg Cell x y l1) (sllseg Cell y z l2))
      (sllseg Cell x z (l1 ++ l2)) :=
  GenericSllPredSig.generic_sllseg_sllseg R Cell.store_data Cell.store_link x y z l1 l2

theorem sllseg_sll (x y : addr) (l1 l2 : List Cell.elem_type) :
    R.derivable1 (R.sepcon (sllseg Cell x y l1) (sll Cell y l2))
      (sll Cell x (l1 ++ l2)) :=
  GenericSllPredSig.generic_sllseg_sll R Cell.store_data Cell.store_link x y l1 l2

theorem sllbseg_2_sllseg (x y z : addr) (l : List Cell.elem_type) :
    R.derivable1 (R.sepcon (sllbseg Cell x y l) (Cell.store_link_slot y z))
      (R.exp addr fun first => R.sepcon (Cell.store_link_slot x first)
        (sllseg Cell first z l)) :=
  GenericSllPredSig.generic_sllbseg_2_sllseg R Cell.store_data Cell.store_link
    Cell.store_link_slot Cell.link_addr Cell.store_link_from_slot x y z l

theorem sllbseg_len1 (x y : addr) (a : Cell.elem_type) (hy : y ≠ 0) :
    R.derivable1 (R.sepcon (Cell.store_link_slot x y) (Cell.store_data y a))
      (sllbseg Cell x (Cell.link_addr y) [a]) :=
  GenericSllPredSig.generic_sllbseg_len1 R Cell.store_data Cell.store_link_slot Cell.link_addr x y a hy

theorem sllbseg_sllbseg (x y z : addr) (l1 l2 : List Cell.elem_type) :
    R.derivable1 (R.sepcon (sllbseg Cell x y l1) (sllbseg Cell y z l2))
      (sllbseg Cell x z (l1 ++ l2)) :=
  GenericSllPredSig.generic_sllbseg_sllbseg R Cell.store_data Cell.store_link_slot
    Cell.link_addr x y z l1 l2

theorem sllseg_0_sll (x : addr) (l : List Cell.elem_type) :
    R.derivable1 (sllseg Cell x 0 l) (sll Cell x l) :=
  GenericSllPredSig.generic_sllseg_0_sll R Cell.store_data Cell.store_link x l

end SllPredSig

-- Preserve the source Coq name. This record supplies functions, not a program
-- layout instance or assumed numeric field offsets.
structure SllFieldAddrSig where
  data_addr : addr → addr
  next_addr : addr → addr

def SllIntPtrCell (Arch : CArchSig) (Endian : CEndianSig)
    (Rules : CStoreRulesSig Arch Endian) (Fields : SllFieldAddrSig) :
    SllCellSig Rules.toContext where
  elem_type := Int
  store_data := fun x a => DerivedPredSig.store_int Arch Endian Rules (Fields.data_addr x) a
  store_link := fun x y => DerivedPredSig.store_ptr Arch Endian Rules (Fields.next_addr x) y
  link_addr := Fields.next_addr
  store_link_slot := DerivedPredSig.store_ptr Arch Endian Rules
  store_link_from_slot := fun _ _ => Rules.toContext.derivable1_refl _

namespace SllIntPtrPredSig

variable (Arch : CArchSig) (Endian : CEndianSig)
variable (Rules : CStoreRulesSig Arch Endian) (Fields : SllFieldAddrSig)

def Cell : SllCellSig Rules.toContext := SllIntPtrCell Arch Endian Rules Fields

def sll : addr → List Int → Rules.expr := SllPredSig.sll (Cell Arch Endian Rules Fields)
def sllseg : addr → addr → List Int → Rules.expr := SllPredSig.sllseg (Cell Arch Endian Rules Fields)
def sllbseg : addr → addr → List Int → Rules.expr := SllPredSig.sllbseg (Cell Arch Endian Rules Fields)

theorem sll_zero (x : addr) (l : List Int) (hx : x = 0) :
    Rules.derivable1 (sll Arch Endian Rules Fields x l)
      (Rules.andp (Rules.coq_prop (l = [])) Rules.emp) :=
  SllPredSig.sll_zero (Cell Arch Endian Rules Fields) x l hx

theorem sll_not_zero (x : addr) (l : List Int) (hx : x ≠ 0) :
    Rules.derivable1 (sll Arch Endian Rules Fields x l)
      (Rules.exp addr fun y => Rules.exp Int fun a => Rules.exp (List Int) fun l0 =>
        Rules.andp (Rules.coq_prop (l = a :: l0))
          (Rules.sepcon
            (Rules.sepcon (DerivedPredSig.store_int Arch Endian Rules (Fields.data_addr x) a)
              (DerivedPredSig.store_ptr Arch Endian Rules (Fields.next_addr x) y))
            (sll Arch Endian Rules Fields y l0))) :=
  SllPredSig.sll_not_zero (Cell Arch Endian Rules Fields) x l hx

theorem sll_not_zero' (x : addr) (l : List Int) (hx : x ≠ 0) :
    Rules.derivable1 (sll Arch Endian Rules Fields x l) (Rules.coq_prop (l ≠ [])) :=
  SllPredSig.sll_not_zero' (Cell Arch Endian Rules Fields) x l hx

theorem sllseg_len1 (x : addr) (a : Int) (y : addr) (hx : x ≠ 0) :
    Rules.derivable1
      (Rules.sepcon (DerivedPredSig.store_int Arch Endian Rules (Fields.data_addr x) a)
        (DerivedPredSig.store_ptr Arch Endian Rules (Fields.next_addr x) y))
      (sllseg Arch Endian Rules Fields x y [a]) :=
  SllPredSig.sllseg_len1 (Cell Arch Endian Rules Fields) x a y hx

theorem sllseg_sllseg (x y z : addr) (l1 l2 : List Int) :
    Rules.derivable1 (Rules.sepcon (sllseg Arch Endian Rules Fields x y l1)
      (sllseg Arch Endian Rules Fields y z l2))
      (sllseg Arch Endian Rules Fields x z (l1 ++ l2)) :=
  SllPredSig.sllseg_sllseg (Cell Arch Endian Rules Fields) x y z l1 l2

theorem sllseg_sll (x y : addr) (l1 l2 : List Int) :
    Rules.derivable1 (Rules.sepcon (sllseg Arch Endian Rules Fields x y l1)
      (sll Arch Endian Rules Fields y l2))
      (sll Arch Endian Rules Fields x (l1 ++ l2)) :=
  SllPredSig.sllseg_sll (Cell Arch Endian Rules Fields) x y l1 l2

theorem sllbseg_2_sllseg (x y z : addr) (l : List Int) :
    Rules.derivable1 (Rules.sepcon (sllbseg Arch Endian Rules Fields x y l)
      (DerivedPredSig.store_ptr Arch Endian Rules y z))
      (Rules.exp addr fun first => Rules.sepcon (DerivedPredSig.store_ptr Arch Endian Rules x first)
        (sllseg Arch Endian Rules Fields first z l)) :=
  SllPredSig.sllbseg_2_sllseg (Cell Arch Endian Rules Fields) x y z l

theorem sllbseg_len1 (x y : addr) (a : Int) (hy : y ≠ 0) :
    Rules.derivable1 (Rules.sepcon (DerivedPredSig.store_ptr Arch Endian Rules x y)
      (DerivedPredSig.store_int Arch Endian Rules (Fields.data_addr y) a))
      (sllbseg Arch Endian Rules Fields x (Fields.next_addr y) [a]) :=
  SllPredSig.sllbseg_len1 (Cell Arch Endian Rules Fields) x y a hy

theorem sllbseg_sllbseg (x y z : addr) (l1 l2 : List Int) :
    Rules.derivable1 (Rules.sepcon (sllbseg Arch Endian Rules Fields x y l1)
      (sllbseg Arch Endian Rules Fields y z l2))
      (sllbseg Arch Endian Rules Fields x z (l1 ++ l2)) :=
  SllPredSig.sllbseg_sllbseg (Cell Arch Endian Rules Fields) x y z l1 l2

theorem sllseg_0_sll (x : addr) (l : List Int) :
    Rules.derivable1 (sllseg Arch Endian Rules Fields x 0 l)
      (sll Arch Endian Rules Fields x l) :=
  SllPredSig.sllseg_0_sll (Cell Arch Endian Rules Fields) x l

end SllIntPtrPredSig

end SimpleC.SL.PredModule
