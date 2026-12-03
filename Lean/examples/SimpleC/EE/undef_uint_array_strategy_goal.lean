import SimpleC.SL.SeparationLogic

namespace SimpleC.EE

open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC

local instance undef_uint_array_strategy_goalSacContext : SacContext := ⟨naive_C_Rules⟩

private noncomputable abbrev uintArray := naive_C_Rules.UIntArray
private noncomputable abbrev intArray := naive_C_Rules.IntArray

def undef_uint_array_strategy3 : Prop :=
  forall (x y p : Int),
    TT && “ x < y ” && emp ** uintArray.undef_seg p x y |--
      (TT && emp ** uintArray.undef_seg p (x + 1) y) **
      ((TT && emp) -*
        (TT && emp ** naive_C_Rules.poly_undef_store FET_uint
          (p + x * sizeof_front_end_type FET_uint)))

def undef_uint_array_strategy4 : Prop :=
  forall (x y z p : Int),
    TT && “ y <= z ” && “ x <= y ” && emp **
      uintArray.undef_seg p x y ** uintArray.undef_seg p y z |--
      (TT && emp) ** ((TT && emp) -* (TT && emp ** uintArray.undef_seg p x z))

def undef_uint_array_strategy5 : Prop :=
  forall (x y z p : Int),
    TT && “ y <= z ” && “ x <= y ” && emp ** uintArray.undef_seg p x z |--
      (TT && emp) **
      ((TT && emp) -*
        (TT && emp ** uintArray.undef_seg p x y ** uintArray.undef_seg p y z))

def undef_uint_array_strategy6 : Prop :=
  TT && emp |--
    (TT && emp) **
    (ALL p : Int, ALL x : Int,
      (TT && emp) -* (TT && emp ** uintArray.undef_seg p x x))

def undef_uint_array_strategy7 : Prop :=
  forall (p n : Int),
    TT && emp ** uintArray.undef_full p n |--
      (TT && emp) ** ((TT && emp) -* (TT && emp ** uintArray.undef_seg p 0 n))

def undef_uint_array_strategy8 : Prop :=
  forall n : Int,
    TT && “ n = 0 ” && emp |--
      (TT && emp) **
      (ALL p : Int, (TT && emp) -* (TT && emp ** uintArray.undef_full p n))

def undef_uint_array_strategy9 : Prop :=
  forall (x y p : Int),
    TT && “ x = y ” && emp ** uintArray.undef_seg p x y |--
      (TT && emp) ** ((TT && emp) -* (TT && emp))

def undef_uint_array_strategy10 : Prop :=
  forall (x1 x y y1 p : Int),
    TT && “ y1 = y ” && “ x1 = x ” && emp ** uintArray.undef_seg p x y |--
      (TT && emp) **
      ((TT && emp) -* (TT && emp ** uintArray.undef_seg p x1 y1))

def undef_uint_array_strategy13 : Prop :=
  forall (x y p : Int),
    TT && “ x < y ” && emp ** intArray.undef_seg p x y |--
      (TT && emp ** intArray.undef_seg p (x + 1) y) **
      ((TT && emp) -*
        (TT && emp ** naive_C_Rules.poly_undef_store FET_int
          (p + x * sizeof_front_end_type FET_int)))

def undef_uint_array_strategy14 : Prop :=
  forall (x y z p : Int),
    TT && “ y <= z ” && “ x <= y ” && emp **
      intArray.undef_seg p x y ** intArray.undef_seg p y z |--
      (TT && emp) ** ((TT && emp) -* (TT && emp ** intArray.undef_seg p x z))

def undef_uint_array_strategy15 : Prop :=
  forall (x y z p : Int),
    TT && “ y <= z ” && “ x <= y ” && emp ** intArray.undef_seg p x z |--
      (TT && emp) **
      ((TT && emp) -*
        (TT && emp ** intArray.undef_seg p x y ** intArray.undef_seg p y z))

def undef_uint_array_strategy16 : Prop :=
  TT && emp |--
    (TT && emp) **
    (ALL p : Int, ALL x : Int,
      (TT && emp) -* (TT && emp ** intArray.undef_seg p x x))

def undef_uint_array_strategy17 : Prop :=
  forall (p n : Int),
    TT && emp ** intArray.undef_full p n |--
      (TT && emp) ** ((TT && emp) -* (TT && emp ** intArray.undef_seg p 0 n))

def undef_uint_array_strategy18 : Prop :=
  forall n : Int,
    TT && “ n = 0 ” && emp |--
      (TT && emp) **
      (ALL p : Int, (TT && emp) -* (TT && emp ** intArray.undef_full p n))

def undef_uint_array_strategy19 : Prop :=
  forall (x y p : Int),
    TT && “ x = y ” && emp ** intArray.undef_seg p x y |--
      (TT && emp) ** ((TT && emp) -* (TT && emp))

def undef_uint_array_strategy20 : Prop :=
  forall (x1 x y y1 p : Int),
    TT && “ y1 = y ” && “ x1 = x ” && emp ** intArray.undef_seg p x y |--
      (TT && emp) **
      ((TT && emp) -* (TT && emp ** intArray.undef_seg p x1 y1))

def undef_uint_array_strategy21 : Prop :=
  forall (n p : Int),
    TT && “ 0 < n ” && emp ** uintArray.undef_full p n |--
      (TT && emp ** uintArray.undef_seg p 1 n) **
      ((TT && emp) -*
        (TT && emp ** naive_C_Rules.poly_undef_store FET_uint
          (p + 0 * sizeof_front_end_type FET_uint)))

def undef_uint_array_strategy22 : Prop :=
  forall (n p : Int),
    TT && “ 0 < n ” && emp ** intArray.undef_full p n |--
      (TT && emp ** intArray.undef_seg p 1 n) **
      ((TT && emp) -*
        (TT && emp ** naive_C_Rules.poly_undef_store FET_int
          (p + 0 * sizeof_front_end_type FET_int)))

def undef_uint_array_strategy2 : Prop :=
  forall (i n p : Int),
    TT && “ 0 <= i ” && “ i < n ” && emp **
      uintArray.undef_missing_i p i 0 n **
      naive_C_Rules.poly_undef_store FET_uint
        (p + i * sizeof_front_end_type FET_uint) |--
      (TT && emp ** uintArray.undef_full p n) **
      ((TT && emp) -* (TT && emp))

def undef_uint_array_strategy12 : Prop :=
  forall (i n p : Int),
    TT && “ 0 <= i ” && “ i < n ” && emp **
      intArray.undef_missing_i p i 0 n **
      naive_C_Rules.poly_undef_store FET_int
        (p + i * sizeof_front_end_type FET_int) |--
      (TT && emp ** intArray.undef_full p n) **
      ((TT && emp) -* (TT && emp))

def undef_uint_array_strategy1 : Prop :=
  forall (i n p : Int),
    TT && “ 0 <= i ” && “ i < n ” && emp ** uintArray.undef_full p n |--
      (TT && emp ** uintArray.undef_missing_i p i 0 n) **
      ((TT && emp) -*
        (TT && emp ** naive_C_Rules.poly_undef_store FET_uint
          (p + i * sizeof_front_end_type FET_uint)))

def undef_uint_array_strategy11 : Prop :=
  forall (i n p : Int),
    TT && “ 0 <= i ” && “ i < n ” && emp ** intArray.undef_full p n |--
      (TT && emp ** intArray.undef_missing_i p i 0 n) **
      ((TT && emp) -*
        (TT && emp ** naive_C_Rules.poly_undef_store FET_int
          (p + i * sizeof_front_end_type FET_int)))

structure undef_uint_array_Strategy_Correct : Type where
  undef_uint_array_strategy3_correctness : undef_uint_array_strategy3
  undef_uint_array_strategy4_correctness : undef_uint_array_strategy4
  undef_uint_array_strategy5_correctness : undef_uint_array_strategy5
  undef_uint_array_strategy6_correctness : undef_uint_array_strategy6
  undef_uint_array_strategy7_correctness : undef_uint_array_strategy7
  undef_uint_array_strategy8_correctness : undef_uint_array_strategy8
  undef_uint_array_strategy9_correctness : undef_uint_array_strategy9
  undef_uint_array_strategy10_correctness : undef_uint_array_strategy10
  undef_uint_array_strategy13_correctness : undef_uint_array_strategy13
  undef_uint_array_strategy14_correctness : undef_uint_array_strategy14
  undef_uint_array_strategy15_correctness : undef_uint_array_strategy15
  undef_uint_array_strategy16_correctness : undef_uint_array_strategy16
  undef_uint_array_strategy17_correctness : undef_uint_array_strategy17
  undef_uint_array_strategy18_correctness : undef_uint_array_strategy18
  undef_uint_array_strategy19_correctness : undef_uint_array_strategy19
  undef_uint_array_strategy20_correctness : undef_uint_array_strategy20
  undef_uint_array_strategy21_correctness : undef_uint_array_strategy21
  undef_uint_array_strategy22_correctness : undef_uint_array_strategy22
  undef_uint_array_strategy2_correctness : undef_uint_array_strategy2
  undef_uint_array_strategy12_correctness : undef_uint_array_strategy12
  undef_uint_array_strategy1_correctness : undef_uint_array_strategy1
  undef_uint_array_strategy11_correctness : undef_uint_array_strategy11

end SimpleC.EE
