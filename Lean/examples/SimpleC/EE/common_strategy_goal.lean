import SimpleC.Verification.StrategyPrelude

namespace SimpleC.EE

open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC

local instance common_strategy_goalSacContext : SacContext := ⟨naive_C_Rules⟩

def common_strategy0 : Prop :=
  forall (A : Type) (x : A),
    TT && “ x = x ” && emp |--
      (TT && emp) ** ((TT && emp) -* (TT && emp))

def common_strategy1 : Prop :=
  TT && emp |--
    (TT && emp) **
      (ALL A : Type, ALL x : A,
        (TT && emp) -* (TT && “ x = x ” && emp))

def common_strategy6 : Prop :=
  forall (ty : front_end_type) (y x : front_end_type_value ty) (p : Int),
    TT && emp ** naive_C_Rules.typed_poly_store ty p x |--
      (TT && “ should_be_equal x y ” && emp **
        naive_C_Rules.typed_poly_store ty p x) **
      ((TT && “ x = y ” && emp ** naive_C_Rules.typed_poly_store ty p y) -*
        (TT && emp ** naive_C_Rules.typed_poly_store ty p y))

def common_strategy19 : Prop :=
  forall (x p : Int),
    TT && emp ** naive_C_Rules.poly_store FET_int p x |--
      (TT && “ x >= INT_MIN ” && emp **
        naive_C_Rules.poly_store FET_int p x) **
      ((TT && emp) -* (TT && emp))

def common_strategy20 : Prop :=
  forall (x p : Int),
    TT && emp ** naive_C_Rules.poly_store FET_int p x |--
      (TT && “ x <= INT_MAX ” && emp **
        naive_C_Rules.poly_store FET_int p x) **
      ((TT && emp) -* (TT && emp))

def common_strategy21 : Prop :=
  forall (x p : Int),
    TT && emp ** naive_C_Rules.poly_store FET_uint p x |--
      (TT && “ x >= 0 ” && emp **
        naive_C_Rules.poly_store FET_uint p x) **
      ((TT && emp) -* (TT && emp))

def common_strategy22 : Prop :=
  forall (x p : Int),
    TT && emp ** naive_C_Rules.poly_store FET_uint p x |--
      (TT && “ x <= UINT_MAX ” && emp **
        naive_C_Rules.poly_store FET_uint p x) **
      ((TT && emp) -* (TT && emp))

def common_strategy36 : Prop :=
  forall (x p : Int),
    TT && emp ** naive_C_Rules.poly_store FET_int64 p x |--
      (TT && “ x >= INT64_MIN ” && emp **
        naive_C_Rules.poly_store FET_int64 p x) **
      ((TT && emp) -* (TT && emp))

def common_strategy37 : Prop :=
  forall (x p : Int),
    TT && emp ** naive_C_Rules.poly_store FET_int64 p x |--
      (TT && “ x <= INT64_MAX ” && emp **
        naive_C_Rules.poly_store FET_int64 p x) **
      ((TT && emp) -* (TT && emp))

def common_strategy38 : Prop :=
  forall (x p : Int),
    TT && emp ** naive_C_Rules.poly_store FET_uint64 p x |--
      (TT && “ x >= 0 ” && emp **
        naive_C_Rules.poly_store FET_uint64 p x) **
      ((TT && emp) -* (TT && emp))

def common_strategy39 : Prop :=
  forall (x p : Int),
    TT && emp ** naive_C_Rules.poly_store FET_uint64 p x |--
      (TT && “ x <= UINT64_MAX ” && emp **
        naive_C_Rules.poly_store FET_uint64 p x) **
      ((TT && emp) -* (TT && emp))

def common_strategy46 : Prop :=
  forall (x p : Int),
    TT && emp ** naive_C_Rules.poly_store FET_bool p x |--
      (TT && “ x >= 0 ” && emp **
        naive_C_Rules.poly_store FET_bool p x) **
      ((TT && emp) -* (TT && emp))

def common_strategy47 : Prop :=
  forall (x p : Int),
    TT && emp ** naive_C_Rules.poly_store FET_bool p x |--
      (TT && “ x <= 1 ” && emp **
        naive_C_Rules.poly_store FET_bool p x) **
      ((TT && emp) -* (TT && emp))

def common_strategy3 : Prop :=
  TT && emp |--
    (TT && emp) **
      (ALL A : Type, ALL y : A, ALL x : A,
        (TT && (“ x = y ” || “ y = x ”) && emp) -*
          (TT && (“ x = y ” || “ y = x ”) && emp))

def common_strategy15 : Prop :=
  forall (ty ty1 : front_end_type) (x : front_end_type_value ty) (y : front_end_type_value ty1) (p : Int),
    TT && emp ** naive_C_Rules.typed_poly_store ty p x **
      naive_C_Rules.typed_poly_store ty1 p y |--
      (TT && “ naive_C_Rules.dup_data_at_error_prop ” && emp **
        naive_C_Rules.typed_poly_store ty p x **
        naive_C_Rules.typed_poly_store ty1 p y) **
      ((TT && emp ** naive_C_Rules.dup_data_at_error p) -* (TT && emp))

def common_strategy16 : Prop :=
  forall (ty ty1 : front_end_type) (x : front_end_type_value ty) (p : Int),
    TT && emp ** naive_C_Rules.typed_poly_store ty p x **
      naive_C_Rules.poly_undef_store ty1 p |--
      (TT && “ naive_C_Rules.dup_data_at_error_prop ” && emp **
        naive_C_Rules.typed_poly_store ty p x **
        naive_C_Rules.poly_undef_store ty1 p) **
      ((TT && emp ** naive_C_Rules.dup_data_at_error p) -* (TT && emp))

def common_strategy17 : Prop :=
  forall (ty ty1 : front_end_type) (p : Int),
    TT && emp ** naive_C_Rules.poly_undef_store ty p **
      naive_C_Rules.poly_undef_store ty1 p |--
      (TT && “ naive_C_Rules.dup_data_at_error_prop ” && emp **
        naive_C_Rules.poly_undef_store ty p **
        naive_C_Rules.poly_undef_store ty1 p) **
      ((TT && emp ** naive_C_Rules.dup_data_at_error p) -* (TT && emp))

def common_strategy12 : Prop :=
  forall (A : Type) (b a : A),
    TT && “ should_be_equal a b ” && emp |--
      (TT && emp) ** ((TT && emp) -* (TT && emp))

def common_strategy13 : Prop :=
  TT && emp |--
    (TT && emp) **
      (ALL A : Type, ALL b : A, ALL a : A,
        (TT && emp) -* (TT && “ should_be_equal a b ” && emp))

def common_strategy18 : Prop :=
  TT && “ naive_C_Rules.dup_data_at_error_prop ” && emp |--
    (TT && emp) ** ((TT && emp) -* (TT && emp))

def common_strategy7 : Prop :=
  forall (ty : front_end_type) (x : front_end_type_value ty) (p : Int),
    TT && emp ** naive_C_Rules.typed_poly_store ty p x |--
      (TT && emp) **
        ((TT && emp) -*
          (TT && emp ** naive_C_Rules.typed_poly_store ty p x))

def common_strategy8 : Prop :=
  forall (ty : front_end_type) (x : front_end_type_value ty) (p : Int),
    TT && emp ** naive_C_Rules.typed_poly_store ty p x |--
      (TT && emp) **
        (ALL y : front_end_type_value ty,
          (TT && “ x = y ” && emp) -*
            (TT && “ x = y ” && emp **
              naive_C_Rules.typed_poly_store ty p y))

def common_strategy9 : Prop :=
  forall (ty : front_end_type) (x : front_end_type_value ty) (p : Int),
    TT && emp ** naive_C_Rules.typed_poly_store ty p x |--
      (TT && emp) **
        ((TT && emp) -*
          (TT && emp ** naive_C_Rules.poly_undef_store ty p))

def common_strategy10 : Prop :=
  forall (ty : front_end_type) (p : Int),
    TT && emp ** naive_C_Rules.poly_undef_store ty p |--
      (TT && emp) **
        ((TT && emp) -*
          (TT && emp ** naive_C_Rules.poly_undef_store ty p))

def common_strategy11 : Prop :=
  forall (ty : front_end_type) (q p : Int) (x : front_end_type_value ty),
    TT && (“ p = q ” || “ q = p ”) && emp **
      naive_C_Rules.typed_poly_store ty p x |--
      (TT && (“ p = q ” || “ q = p ”) && emp) **
        (ALL y : front_end_type_value ty,
          (TT && “ x = y ” && emp) -*
            (TT && emp ** naive_C_Rules.typed_poly_store ty q y))

def common_strategy23 : Prop :=
  forall n : Int,
    TT && “ n > 0 ” && emp |--
      (TT && emp) **
        (ALL x : Int,
          (TT && emp) -*
            (TT && “ unsigned_last_nbits x n >= 0 ” && emp))

def common_strategy14 : Prop :=
  TT && emp |--
    (TT && emp) **
      (ALL ty : front_end_type, ALL x : front_end_type_value ty, ALL p : Int,
        (TT && emp ** naive_C_Rules.typed_poly_store ty p x) -*
          (TT && emp ** naive_C_Rules.poly_undef_store ty p))

structure common_Strategy_Correct : Type where
  common_strategy0_correctness : common_strategy0
  common_strategy1_correctness : common_strategy1
  common_strategy6_correctness : common_strategy6
  common_strategy19_correctness : common_strategy19
  common_strategy20_correctness : common_strategy20
  common_strategy21_correctness : common_strategy21
  common_strategy22_correctness : common_strategy22
  common_strategy36_correctness : common_strategy36
  common_strategy37_correctness : common_strategy37
  common_strategy38_correctness : common_strategy38
  common_strategy39_correctness : common_strategy39
  common_strategy46_correctness : common_strategy46
  common_strategy47_correctness : common_strategy47
  common_strategy3_correctness : common_strategy3
  common_strategy15_correctness : common_strategy15
  common_strategy16_correctness : common_strategy16
  common_strategy17_correctness : common_strategy17
  common_strategy12_correctness : common_strategy12
  common_strategy13_correctness : common_strategy13
  common_strategy18_correctness : common_strategy18
  common_strategy7_correctness : common_strategy7
  common_strategy8_correctness : common_strategy8
  common_strategy9_correctness : common_strategy9
  common_strategy10_correctness : common_strategy10
  common_strategy11_correctness : common_strategy11
  common_strategy23_correctness : common_strategy23
  common_strategy14_correctness : common_strategy14

end SimpleC.EE
