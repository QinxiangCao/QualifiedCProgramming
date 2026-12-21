import SimpleC.EE.sll_shape_lib

namespace SimpleC.EE

open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC

local instance sll_shape_strategy_goalSacContext : SacContext := ⟨naive_C_Rules⟩

variable [SimpleC.SL.CNotation.CEnv]

def sll_shape_strategy3 : Prop :=
  TT && emp ** listrep 0 |--
    (TT && emp) ** ((TT && emp) -* (TT && emp))

def sll_shape_strategy4 : Prop :=
  TT && emp |--
    (TT && emp) ** ((TT && emp) -* (TT && emp ** listrep 0))

def sll_shape_strategy5 : Prop :=
  forall p : Int,
    TT && (“ p = 0 ” || “ 0 = p ”) && emp |--
      (TT && (“ p = 0 ” || “ 0 = p ”) && emp) **
      ((TT && emp) -* (TT && emp ** listrep p))

def sll_shape_strategy14 : Prop :=
  TT && emp |--
    (TT && emp) **
    (ALL p : Int,
      (TT && emp ** listrep p) -*
      (TT && emp ** lseg p p ** listrep p))

def sll_shape_strategy15 : Prop :=
  TT && emp |--
    (TT && emp) **
    (ALL q : Int, ALL p : Int,
      (TT && emp **
        (naive_C_Rules.poly_store FET_int (data_addr p) q ||
          naive_C_Rules.poly_store FET_ptr (next_addr p) q)) -*
      (TT && emp ** lseg p p **
        (naive_C_Rules.poly_store FET_int (data_addr p) q ||
          naive_C_Rules.poly_store FET_ptr (next_addr p) q)))

def sll_shape_strategy23 : Prop :=
  TT && emp |--
    (TT && emp) **
    (ALL p : Int, (TT && emp) -* (TT && emp ** lseg p p))

def sll_shape_strategy6 : Prop :=
  forall p : Int,
    TT && (“ p = 0 ” || “ 0 = p ”) && emp ** listrep p |--
      (TT && (“ p = 0 ” || “ 0 = p ”) && emp) **
      ((TT && emp) -* (TT && emp))

def sll_shape_strategy10 : Prop :=
  forall (p q : Int),
    TT && emp ** lseg p q |--
      (TT && emp) **
      ((TT && emp ** listrep q) -* (TT && emp ** listrep p))

def sll_shape_strategy16 : Prop :=
  forall (q p z : Int),
    TT && (“ q ≠ 0 ” || “ 0 ≠ q ”) && emp **
      lseg p q ** naive_C_Rules.poly_store FET_ptr (next_addr q) z |--
      (TT && (“ q ≠ 0 ” || “ 0 ≠ q ”) && emp) **
      (ALL h : Int,
        (TT && emp ** naive_C_Rules.poly_store FET_int (data_addr q) h) -*
        (TT && emp ** lseg p z))

def sll_shape_strategy21 : Prop :=
  forall (q p : Int),
    TT && “ q = 0 ” && emp ** listrep p |--
      (TT && emp) ** ((TT && emp) -* (TT && emp ** lseg p q))

def sll_shape_strategy11 : Prop :=
  forall (p q : Int),
    TT && (“ p ≠ 0 ” || “ 0 ≠ p ”) && emp **
      (naive_C_Rules.poly_store FET_int (data_addr p) q ||
        naive_C_Rules.poly_store FET_ptr (next_addr p) q) |--
      (TT && (“ p ≠ 0 ” || “ 0 ≠ p ”) && emp **
        (naive_C_Rules.poly_store FET_int (data_addr p) q ||
          naive_C_Rules.poly_store FET_ptr (next_addr p) q)) **
      (ALL x : Int, ALL y : Int,
        (TT && emp ** naive_C_Rules.poly_store FET_int (data_addr p) x **
          naive_C_Rules.poly_store FET_ptr (next_addr p) y ** listrep y) -*
        (TT && emp ** listrep p))

def sll_shape_strategy17 : Prop :=
  forall (p q : Int),
    TT && (“ p ≠ 0 ” || “ 0 ≠ p ”) && emp **
      naive_C_Rules.poly_store FET_ptr (next_addr p) q |--
      (TT && (“ p ≠ 0 ” || “ 0 ≠ p ”) && emp **
        naive_C_Rules.poly_store FET_ptr (next_addr p) q) **
      (ALL x : Int, ALL y : Int, ALL z : Int,
        (TT && emp ** naive_C_Rules.poly_store FET_int (data_addr p) x **
          naive_C_Rules.poly_store FET_ptr (next_addr p) y ** lseg y z) -*
        (TT && emp ** lseg p z))

def sll_shape_strategy18 : Prop :=
  forall (p q : Int),
    TT && emp ** lseg p q |--
      (TT && emp) **
      (ALL z : Int, (TT && emp ** lseg q z) -* (TT && emp ** lseg p z))

def sll_shape_strategy19 : Prop :=
  TT && emp |--
    (TT && emp) **
    (ALL p : Int,
      (TT && (“ p ≠ 0 ” || “ 0 ≠ p ”) && emp) -*
      (TT && (“ p ≠ 0 ” || “ 0 ≠ p ”) && emp ** lseg p p))

def sll_shape_strategy20 : Prop :=
  forall (q p : Int),
    TT && “ p = 0 ” && “ q = 0 ” && emp |--
      (TT && emp) ** ((TT && emp) -* (TT && emp ** lseg p q))

def sll_shape_strategy7 : Prop :=
  forall p : Int,
    TT && emp ** listrep p |--
      (TT && emp) ** ((TT && emp) -* (TT && emp ** listrep p))

def sll_shape_strategy8 : Prop :=
  forall p : Int,
    TT && (“ p ≠ 0 ” || “ 0 ≠ p ”) && emp ** listrep p |--
      EX x : Int, EX y : Int,
        (TT && (“ p ≠ 0 ” || “ 0 ≠ p ”) && emp **
          naive_C_Rules.poly_store FET_int (data_addr p) x **
          naive_C_Rules.poly_store FET_ptr (next_addr p) y ** listrep y) **
        (ALL q : Int,
          (TT && emp **
            (naive_C_Rules.poly_store FET_int (data_addr p) q ||
              naive_C_Rules.poly_store FET_ptr (next_addr p) q)) -*
          (TT && emp **
            (naive_C_Rules.poly_store FET_int (data_addr p) q ||
              naive_C_Rules.poly_store FET_ptr (next_addr p) q)))

def sll_shape_strategy9 : Prop :=
  forall p : Int,
    TT && (“ p ≠ 0 ” || “ 0 ≠ p ”) && emp |--
      (TT && (“ p ≠ 0 ” || “ 0 ≠ p ”) && emp) **
      (ALL x : Int, ALL y : Int,
        (TT && emp ** naive_C_Rules.poly_store FET_int (data_addr p) x **
          naive_C_Rules.poly_store FET_ptr (next_addr p) y ** listrep y) -*
        (TT && emp ** listrep p))

def sll_shape_strategy22 : Prop :=
  forall (p q : Int),
    TT && (“ p ≠ q ” || “ q ≠ p ”) &&
      (“ p ≠ 0 ” || “ 0 ≠ p ”) && emp ** lseg p q |--
      EX x : Int, EX y : Int,
        (TT && (“ p ≠ q ” || “ q ≠ p ”) &&
          (“ p ≠ 0 ” || “ 0 ≠ p ”) && emp **
          naive_C_Rules.poly_store FET_int (data_addr p) x **
          naive_C_Rules.poly_store FET_ptr (next_addr p) y ** lseg y q) **
        (ALL v : Int, ALL n : Int,
          (TT && emp **
            (naive_C_Rules.poly_store FET_int (data_addr p) v ||
              naive_C_Rules.poly_store FET_ptr (next_addr p) n)) -*
          (TT && emp **
            (naive_C_Rules.poly_store FET_int (data_addr p) v ||
              naive_C_Rules.poly_store FET_ptr (next_addr p) n)))

structure sll_shape_Strategy_Correct : Type where
  sll_shape_strategy3_correctness : sll_shape_strategy3
  sll_shape_strategy4_correctness : sll_shape_strategy4
  sll_shape_strategy5_correctness : sll_shape_strategy5
  sll_shape_strategy14_correctness : sll_shape_strategy14
  sll_shape_strategy15_correctness : sll_shape_strategy15
  sll_shape_strategy23_correctness : sll_shape_strategy23
  sll_shape_strategy6_correctness : sll_shape_strategy6
  sll_shape_strategy10_correctness : sll_shape_strategy10
  sll_shape_strategy16_correctness : sll_shape_strategy16
  sll_shape_strategy21_correctness : sll_shape_strategy21
  sll_shape_strategy11_correctness : sll_shape_strategy11
  sll_shape_strategy17_correctness : sll_shape_strategy17
  sll_shape_strategy18_correctness : sll_shape_strategy18
  sll_shape_strategy19_correctness : sll_shape_strategy19
  sll_shape_strategy20_correctness : sll_shape_strategy20
  sll_shape_strategy7_correctness : sll_shape_strategy7
  sll_shape_strategy8_correctness : sll_shape_strategy8
  sll_shape_strategy9_correctness : sll_shape_strategy9
  sll_shape_strategy22_correctness : sll_shape_strategy22

end SimpleC.EE
