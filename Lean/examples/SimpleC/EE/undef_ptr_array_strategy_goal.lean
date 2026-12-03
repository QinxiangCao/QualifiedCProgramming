import SimpleC.SL.SeparationLogic

namespace SimpleC.EE

open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC

local instance undef_ptr_array_strategy_goalSacContext : SacContext := ⟨naive_C_Rules⟩

private noncomputable abbrev ptrArray := naive_C_Rules.PtrArray

def undef_ptr_array_strategy3 : Prop :=
  forall (x y p : Int),
    TT && “ x < y ” && emp ** ptrArray.undef_seg p x y |--
      (TT && emp ** ptrArray.undef_seg p (x + 1) y) **
      ((TT && emp) -*
        (TT && emp ** naive_C_Rules.poly_undef_store FET_ptr
          (p + x * sizeof_front_end_type FET_ptr)))

def undef_ptr_array_strategy4 : Prop :=
  forall (x y z p : Int),
    TT && “ y <= z ” && “ x <= y ” && emp **
      ptrArray.undef_seg p x y ** ptrArray.undef_seg p y z |--
      (TT && emp) ** ((TT && emp) -* (TT && emp ** ptrArray.undef_seg p x z))

def undef_ptr_array_strategy5 : Prop :=
  forall (x y z p : Int),
    TT && “ y <= z ” && “ x <= y ” && emp ** ptrArray.undef_seg p x z |--
      (TT && emp) **
      ((TT && emp) -*
        (TT && emp ** ptrArray.undef_seg p x y ** ptrArray.undef_seg p y z))

def undef_ptr_array_strategy6 : Prop :=
  TT && emp |--
    (TT && emp) **
    (ALL p : Int, ALL x : Int,
      (TT && emp) -* (TT && emp ** ptrArray.undef_seg p x x))

def undef_ptr_array_strategy7 : Prop :=
  forall (p n : Int),
    TT && emp ** ptrArray.undef_full p n |--
      (TT && emp) ** ((TT && emp) -* (TT && emp ** ptrArray.undef_seg p 0 n))

def undef_ptr_array_strategy8 : Prop :=
  forall n : Int,
    TT && “ n = 0 ” && emp |--
      (TT && emp) **
      (ALL p : Int, (TT && emp) -* (TT && emp ** ptrArray.undef_full p n))

def undef_ptr_array_strategy9 : Prop :=
  forall (x y p : Int),
    TT && “ x = y ” && emp ** ptrArray.undef_seg p x y |--
      (TT && emp) ** ((TT && emp) -* (TT && emp))

def undef_ptr_array_strategy10 : Prop :=
  forall (x1 x y y1 p : Int),
    TT && “ y1 = y ” && “ x1 = x ” && emp ** ptrArray.undef_seg p x y |--
      (TT && emp) **
      ((TT && emp) -* (TT && emp ** ptrArray.undef_seg p x1 y1))

def undef_ptr_array_strategy2 : Prop :=
  forall (i n p : Int),
    TT && “ 0 <= i ” && “ i < n ” && emp **
      ptrArray.undef_missing_i p i 0 n **
      naive_C_Rules.poly_undef_store FET_ptr
        (p + i * sizeof_front_end_type FET_ptr) |--
      (TT && emp ** ptrArray.undef_full p n) **
      ((TT && emp) -* (TT && emp))

def undef_ptr_array_strategy1 : Prop :=
  forall (i n p : Int),
    TT && “ 0 <= i ” && “ i < n ” && emp ** ptrArray.undef_full p n |--
      (TT && emp ** ptrArray.undef_missing_i p i 0 n) **
      ((TT && emp) -*
        (TT && emp ** naive_C_Rules.poly_undef_store FET_ptr
          (p + i * sizeof_front_end_type FET_ptr)))

structure undef_ptr_array_Strategy_Correct : Type where
  undef_ptr_array_strategy3_correctness : undef_ptr_array_strategy3
  undef_ptr_array_strategy4_correctness : undef_ptr_array_strategy4
  undef_ptr_array_strategy5_correctness : undef_ptr_array_strategy5
  undef_ptr_array_strategy6_correctness : undef_ptr_array_strategy6
  undef_ptr_array_strategy7_correctness : undef_ptr_array_strategy7
  undef_ptr_array_strategy8_correctness : undef_ptr_array_strategy8
  undef_ptr_array_strategy9_correctness : undef_ptr_array_strategy9
  undef_ptr_array_strategy10_correctness : undef_ptr_array_strategy10
  undef_ptr_array_strategy2_correctness : undef_ptr_array_strategy2
  undef_ptr_array_strategy1_correctness : undef_ptr_array_strategy1

end SimpleC.EE
