import SimpleC.SL.SeparationLogic

namespace SimpleC.EE

open AUXLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC

local instance ptr_array_strategy_goalSacContext : SacContext := ⟨naive_C_Rules⟩

private noncomputable abbrev ptrArray := naive_C_Rules.PtrArray

def ptr_array_strategy1 : Prop :=
  forall (i n p : Int) (l : List Int),
    TT && “ 0 <= i ” && “ i < n ” && emp ** ptrArray.full p n l |--
      (TT && emp ** ptrArray.missing_i p i 0 n l) **
      (ALL v : Int, (TT && “ v = Znth i l 0 ” && emp) -*
        (TT && emp ** naive_C_Rules.poly_store FET_ptr
          (p + i * sizeof_front_end_type FET_ptr) v))

def ptr_array_strategy4 : Prop :=
  forall (p : Int) (l1 : List Int) (n : Int),
    TT && emp ** ptrArray.full p n l1 |--
      (TT && emp) **
      (ALL l2 : List Int, (TT && “ l1 = l2 ” && emp) -*
        (TT && emp ** ptrArray.full p n l2))

def ptr_array_strategy5 : Prop :=
  forall (p v : Int) (l : List Int) (n i : Int),
    TT && emp ** ptrArray.missing_i p i v n l |--
      (TT && emp) **
      ((TT && emp) -* (TT && emp ** ptrArray.missing_i p i v n l))

def ptr_array_strategy6 : Prop :=
  forall (p y : Int) (l1 : List Int) (x : Int),
    TT && emp ** ptrArray.seg p x y l1 |--
      (TT && emp) **
      (ALL l2 : List Int, (TT && “ l1 = l2 ” && emp) -*
        (TT && emp ** ptrArray.seg p x y l2))

def ptr_array_strategy7 : Prop :=
  forall (i y x p : Int) (l : List Int),
    TT && “ x <= i ” && “ i < y ” && emp ** ptrArray.seg p x y l |--
      (TT && emp ** ptrArray.missing_i p i x y l) **
      (ALL v : Int, (TT && “ v = Znth (i - x) l 0 ” && emp) -*
        (TT && emp ** naive_C_Rules.poly_store FET_ptr
          (p + i * sizeof_front_end_type FET_ptr) v))

def ptr_array_strategy8 : Prop :=
  forall (x y z : Int) (l1 : List Int) (p : Int) (l2 : List Int),
    TT && “ y <= z ” && “ x <= y ” && emp **
      ptrArray.seg p x y l1 ** ptrArray.seg p y z l2 |--
      (TT && emp) **
      (ALL l3 : List Int, (TT && “ l3 = l1 ++ l2 ” && emp) -*
        (TT && emp ** ptrArray.seg p x z l3))

def ptr_array_strategy9 : Prop :=
  forall (x y z p : Int) (l3 : List Int),
    TT && “ y <= z ” && “ x <= y ” && emp ** ptrArray.seg p x z l3 |--
      (TT && emp) **
      (ALL l1 : List Int, ALL l2 : List Int,
        (TT && “ l3 = l1 ++ l2 ” && “ Zlength l1 = y - x ” && emp) -*
        (TT && emp ** ptrArray.seg p x y l1 ** ptrArray.seg p y z l2))

def ptr_array_strategy10 : Prop :=
  TT && emp |--
    (TT && emp) **
    (ALL l : List Int, ALL p : Int, ALL x : Int,
      (TT && “ l = [] ” && emp) -*
      (TT && emp ** ptrArray.seg p x x l))

def ptr_array_strategy13 : Prop :=
  forall (m n p : Int),
    TT && “ m <= n ” && “ 0 <= m ” && emp ** ptrArray.seg_shape p 0 m |--
      (TT && emp) **
      ((TT && emp ** ptrArray.undef_seg p m n) -*
        (TT && emp ** ptrArray.undef_full p n))

def ptr_array_strategy2 : Prop :=
  forall (i n : Int) (l : List Int) (p : Int),
    TT && “ 0 <= i ” && “ i < n ” && emp **
      ptrArray.missing_i p i 0 n l **
      naive_C_Rules.poly_store FET_ptr
        (p + i * sizeof_front_end_type FET_ptr) (Znth i l 0) |--
      (TT && emp ** ptrArray.full p n l) **
      ((TT && emp) -* (TT && emp))

def ptr_array_strategy11 : Prop :=
  forall (i y x : Int) (l : List Int) (p : Int),
    TT && “ x <= i ” && “ i < y ” && emp **
      ptrArray.missing_i p i x y l **
      naive_C_Rules.poly_store FET_ptr
        (p + i * sizeof_front_end_type FET_ptr) (Znth (i - x) l 0) |--
      (TT && emp ** ptrArray.seg p x y l) **
      ((TT && emp) -* (TT && emp))

def ptr_array_strategy3 : Prop :=
  forall (i n : Int) (l : List Int) (v p : Int),
    TT && “ 0 <= i ” && “ i < n ” && emp **
      ptrArray.missing_i p i 0 n l **
      naive_C_Rules.poly_store FET_ptr
        (p + i * sizeof_front_end_type FET_ptr) v |--
      (TT && emp ** ptrArray.full p n (replace_Znth i v l)) **
      ((TT && emp) -* (TT && emp))

def ptr_array_strategy12 : Prop :=
  forall (i y x : Int) (l : List Int) (v p : Int),
    TT && “ x <= i ” && “ i < y ” && emp **
      ptrArray.missing_i p i x y l **
      naive_C_Rules.poly_store FET_ptr
        (p + i * sizeof_front_end_type FET_ptr) v |--
      (TT && emp ** ptrArray.seg p x y (replace_Znth (i - x) v l)) **
      ((TT && emp) -* (TT && emp))

structure ptr_array_Strategy_Correct : Type where
  ptr_array_strategy1_correctness : ptr_array_strategy1
  ptr_array_strategy4_correctness : ptr_array_strategy4
  ptr_array_strategy5_correctness : ptr_array_strategy5
  ptr_array_strategy6_correctness : ptr_array_strategy6
  ptr_array_strategy7_correctness : ptr_array_strategy7
  ptr_array_strategy8_correctness : ptr_array_strategy8
  ptr_array_strategy9_correctness : ptr_array_strategy9
  ptr_array_strategy10_correctness : ptr_array_strategy10
  ptr_array_strategy13_correctness : ptr_array_strategy13
  ptr_array_strategy2_correctness : ptr_array_strategy2
  ptr_array_strategy11_correctness : ptr_array_strategy11
  ptr_array_strategy3_correctness : ptr_array_strategy3
  ptr_array_strategy12_correctness : ptr_array_strategy12

end SimpleC.EE
