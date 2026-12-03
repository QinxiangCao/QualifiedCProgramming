import SimpleC.SL.SeparationLogic

namespace SimpleC.EE

open AUXLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC

local instance mixed_ptr_array_strategy_goalSacContext : SacContext := ⟨naive_C_Rules⟩

private noncomputable abbrev ptrArray := naive_C_Rules.PtrArray

def mixed_ptr_array_strategy1 : Prop :=
  forall (i n p : Int) (l : List (Option Int)),
    TT && “ 0 <= i ” && “ i < n ” && emp ** ptrArray.mixed_full p n l |--
      (TT && emp ** ptrArray.mixed_missing_i p i 0 n l) **
      (ALL v : Int, ALL v1 : Int, ALL defaultValue : Option Int,
        (TT && “ Znth i l defaultValue = some v1 ” && “ v = v1 ” && emp) -*
        (TT && emp ** naive_C_Rules.poly_store FET_ptr
          (p + i * sizeof_front_end_type FET_ptr) v))

def mixed_ptr_array_strategy4 : Prop :=
  forall (p : Int) (l1 : List (Option Int)) (n : Int),
    TT && emp ** ptrArray.mixed_full p n l1 |--
      (TT && emp) **
      (ALL l2 : List (Option Int), (TT && “ l1 = l2 ” && emp) -*
        (TT && emp ** ptrArray.mixed_full p n l2))

def mixed_ptr_array_strategy5 : Prop :=
  forall (p v : Int) (l : List (Option Int)) (n i : Int),
    TT && emp ** ptrArray.mixed_missing_i p i v n l |--
      (TT && emp) **
      ((TT && emp) -* (TT && emp ** ptrArray.mixed_missing_i p i v n l))

def mixed_ptr_array_strategy6 : Prop :=
  forall (p y : Int) (l1 : List (Option Int)) (x : Int),
    TT && emp ** ptrArray.mixed_seg p x y l1 |--
      (TT && emp) **
      (ALL l2 : List (Option Int), (TT && “ l1 = l2 ” && emp) -*
        (TT && emp ** ptrArray.mixed_seg p x y l2))

def mixed_ptr_array_strategy7 : Prop :=
  forall (i y x p : Int) (l : List (Option Int)),
    TT && “ x <= i ” && “ i < y ” && emp ** ptrArray.mixed_seg p x y l |--
      (TT && emp ** ptrArray.mixed_missing_i p i x y l) **
      (ALL v : Int, ALL v1 : Int, ALL defaultValue : Option Int,
        (TT && “ some v1 = Znth (i - x) l defaultValue ” && “ v = v1 ” && emp) -*
        (TT && emp ** naive_C_Rules.poly_store FET_ptr
          (p + i * sizeof_front_end_type FET_ptr) v))

def mixed_ptr_array_strategy8 : Prop :=
  forall (x y z : Int) (l1 : List (Option Int)) (p : Int)
      (l2 : List (Option Int)),
    TT && “ y <= z ” && “ x <= y ” && emp **
      ptrArray.mixed_seg p x y l1 ** ptrArray.mixed_seg p y z l2 |--
      (TT && emp) **
      (ALL l3 : List (Option Int), (TT && “ l3 = l1 ++ l2 ” && emp) -*
        (TT && emp ** ptrArray.mixed_seg p x z l3))

def mixed_ptr_array_strategy9 : Prop :=
  forall (x y z p : Int) (l3 : List (Option Int)),
    TT && “ y <= z ” && “ x <= y ” && emp ** ptrArray.mixed_seg p x z l3 |--
      (TT && emp) **
      (ALL l1 : List (Option Int), ALL l2 : List (Option Int),
        (TT && “ l3 = l1 ++ l2 ” && “ Zlength l1 = y - x ” && emp) -*
        (TT && emp ** ptrArray.mixed_seg p x y l1 ** ptrArray.mixed_seg p y z l2))

def mixed_ptr_array_strategy10 : Prop :=
  TT && emp |--
    (TT && emp) **
    (ALL l : List (Option Int), ALL p : Int, ALL x : Int,
      (TT && “ l = [] ” && emp) -*
      (TT && emp ** ptrArray.mixed_seg p x x l))

def mixed_ptr_array_strategy13 : Prop :=
  forall (i n p : Int) (l : List (Option Int)),
    TT && “ 0 <= i ” && “ i < n ” && emp ** ptrArray.mixed_full p n l |--
      (TT && emp ** ptrArray.mixed_missing_i p i 0 n l) **
      ((TT && emp) -*
        (TT && emp ** naive_C_Rules.poly_undef_store FET_ptr
          (p + i * sizeof_front_end_type FET_ptr)))

def mixed_ptr_array_strategy2 : Prop :=
  forall (v : Int) (l : List (Option Int)) (i : Int)
      (defaultValue : Option Int) (n p : Int),
    TT && “ 0 <= i ” && “ i < n ” && “ some v = Znth i l defaultValue ” && emp **
      ptrArray.mixed_missing_i p i 0 n l **
      naive_C_Rules.poly_store FET_ptr
        (p + i * sizeof_front_end_type FET_ptr) v |--
      (TT && emp ** ptrArray.mixed_full p n l) **
      ((TT && emp) -* (TT && emp))

def mixed_ptr_array_strategy11 : Prop :=
  forall (v : Int) (l : List (Option Int)) (x i : Int)
      (defaultValue : Option Int) (y p : Int),
    TT && “ x <= i ” && “ i < y ” &&
      “ some v = Znth (i - x) l defaultValue ” && emp **
      ptrArray.mixed_missing_i p i x y l **
      naive_C_Rules.poly_store FET_ptr
        (p + i * sizeof_front_end_type FET_ptr) v |--
      (TT && emp ** ptrArray.mixed_seg p x y l) **
      ((TT && emp) -* (TT && emp))

def mixed_ptr_array_strategy17 : Prop :=
  forall (p : Int) (l : List (Option Int)) (n : Int),
    TT && emp ** ptrArray.mixed_full p n l |--
      (TT && emp) **
      ((TT && emp) -* (TT && emp ** ptrArray.undef_full p n))

def mixed_ptr_array_strategy3 : Prop :=
  forall (i n : Int) (l : List (Option Int)) (v p : Int),
    TT && “ 0 <= i ” && “ i < n ” && emp **
      ptrArray.mixed_missing_i p i 0 n l **
      naive_C_Rules.poly_store FET_ptr
        (p + i * sizeof_front_end_type FET_ptr) v |--
      (TT && emp ** ptrArray.mixed_full p n (replace_Znth i (some v) l)) **
      ((TT && emp) -* (TT && emp))

def mixed_ptr_array_strategy15 : Prop :=
  forall (i n : Int) (l : List (Option Int)) (p : Int),
    TT && “ 0 <= i ” && “ i < n ” && emp **
      ptrArray.mixed_missing_i p i 0 n l **
      naive_C_Rules.poly_undef_store FET_ptr
        (p + i * sizeof_front_end_type FET_ptr) |--
      (TT && emp ** ptrArray.mixed_full p n (replace_Znth i none l)) **
      ((TT && emp) -* (TT && emp))

def mixed_ptr_array_strategy12 : Prop :=
  forall (i y x : Int) (l : List (Option Int)) (v p : Int),
    TT && “ x <= i ” && “ i < y ” && emp **
      ptrArray.mixed_missing_i p i x y l **
      naive_C_Rules.poly_store FET_ptr
        (p + i * sizeof_front_end_type FET_ptr) v |--
      (TT && emp ** ptrArray.mixed_seg p x y
        (replace_Znth (i - x) (some v) l)) **
      ((TT && emp) -* (TT && emp))

def mixed_ptr_array_strategy16 : Prop :=
  forall (i n : Int) (defaultValue : Option Int) (v p : Int),
    TT && “ 0 <= i ” && “ i < n ” && emp **
      ptrArray.undef_missing_i p i 0 n **
      naive_C_Rules.poly_store FET_ptr
        (p + i * sizeof_front_end_type FET_ptr) v |--
    EX l : List (Option Int),
      (TT && “ SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.SingleSome l i v ” &&
        “ Znth i l defaultValue = some v ” && emp ** ptrArray.mixed_full p n l) **
      ((TT && emp) -* (TT && emp))

structure mixed_ptr_array_Strategy_Correct : Type where
  mixed_ptr_array_strategy1_correctness : mixed_ptr_array_strategy1
  mixed_ptr_array_strategy4_correctness : mixed_ptr_array_strategy4
  mixed_ptr_array_strategy5_correctness : mixed_ptr_array_strategy5
  mixed_ptr_array_strategy6_correctness : mixed_ptr_array_strategy6
  mixed_ptr_array_strategy7_correctness : mixed_ptr_array_strategy7
  mixed_ptr_array_strategy8_correctness : mixed_ptr_array_strategy8
  mixed_ptr_array_strategy9_correctness : mixed_ptr_array_strategy9
  mixed_ptr_array_strategy10_correctness : mixed_ptr_array_strategy10
  mixed_ptr_array_strategy13_correctness : mixed_ptr_array_strategy13
  mixed_ptr_array_strategy2_correctness : mixed_ptr_array_strategy2
  mixed_ptr_array_strategy11_correctness : mixed_ptr_array_strategy11
  mixed_ptr_array_strategy17_correctness : mixed_ptr_array_strategy17
  mixed_ptr_array_strategy3_correctness : mixed_ptr_array_strategy3
  mixed_ptr_array_strategy15_correctness : mixed_ptr_array_strategy15
  mixed_ptr_array_strategy12_correctness : mixed_ptr_array_strategy12
  mixed_ptr_array_strategy16_correctness : mixed_ptr_array_strategy16

end SimpleC.EE
