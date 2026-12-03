import Flocq.IEEE754.BinarySingleNaN

/-! Lean-only bridge between the two source integer kernels.
This is not the real-rounding correctness theorem from `BinarySingleNaN.v`.
-/
namespace Flocq.Compatibility.SpecFloat

open Coq.Numbers.BinNums Coq.Floats.SpecFloat Flocq.IEEE754.BinarySingleNaN Flocq.Calc.Round

theorem choice_mode_NE_eq_spec (s : Bool) (m : Int) (l : location) :
    choice_mode mode_NE s m l = round_nearest_even m l := by
  cases l with
  | loc_Exact => rfl
  | loc_Inexact c =>
      cases c <;> by_cases h : m % 2 = 0 <;>
        simp [choice_mode, round_N, cond_incr, round_nearest_even, h]

theorem binary_round_aux_NE_eq_spec (prec emax : Int) (s : Bool)
    (m e : Int) (l : location) :
    Flocq.IEEE754.BinarySingleNaN.binary_round_aux prec emax mode_NE s m e l =
      Coq.Floats.SpecFloat.binary_round_aux prec emax s m e l := by
  simp only [Flocq.IEEE754.BinarySingleNaN.binary_round_aux,
    Coq.Floats.SpecFloat.binary_round_aux, choice_mode_NE_eq_spec,
    binary_fit_aux, binary_overflow, overflow_to_inf]
  rfl

theorem binary_round_NE_eq_spec (prec emax : Int) (s : Bool) (m : positive) (e : Int) :
    Flocq.IEEE754.BinarySingleNaN.binary_round prec emax mode_NE s m e =
      Coq.Floats.SpecFloat.binary_round prec emax s m e := by
  simp only [Flocq.IEEE754.BinarySingleNaN.binary_round, Coq.Floats.SpecFloat.binary_round,
    shl_align_fexp, binary_round_aux_NE_eq_spec]

end Flocq.Compatibility.SpecFloat
