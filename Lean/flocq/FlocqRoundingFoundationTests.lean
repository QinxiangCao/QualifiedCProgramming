import Flocq.IEEE754.Binary
import Lean.Util.CollectAxioms

namespace FlocqRoundingFoundationTests

open Coq.Numbers.BinNums
open Coq.Floats.SpecFloat (cond_Zopp canonical_mantissa bounded)
open Flocq.Core.Zaux Flocq.Core.Raux Flocq.Core.Defs Flocq.Core.Float_prop
open Flocq.Core.Generic_fmt Flocq.Core.Round_NE Flocq.Core.Digits
open Flocq.Calc.Bracket Flocq.Calc.Round
open Flocq.IEEE754.BinarySingleNaN

-- Explicit source constructors must also work as named patterns and case labels.
example (x y : Real) (h : x < y) : Rcompare_prop x y .lt := Rcompare_Lt_ x y h
example (x y : Real) (h : x = y) : Rcompare_prop x y .eq := Rcompare_Eq_ x y h
example (x y : Real) (h : y < x) : Rcompare_prop x y .gt := Rcompare_Gt_ x y h

def comparisonView (x y : Real) : Ordering → Prop
  | .lt => x < y
  | .eq => x = y
  | .gt => y < x

example (x y : Real) (c : Ordering) (h : Rcompare_prop x y c) : comparisonView x y c :=
  match h with
  | Rcompare_Lt_ _ _ h => h
  | Rcompare_Eq_ _ _ h => h
  | Rcompare_Gt_ _ _ h => h

example (x y : Real) (c : Ordering) (h : Rcompare_prop x y c) : comparisonView x y c := by
  cases h with
  | Rcompare_Lt_ h | Rcompare_Eq_ h | Rcompare_Gt_ h => exact h

def boolComparisonView (x y : Real) : Bool → Prop
  | true => x < y
  | false => y ≤ x

example (x y : Real) (b : Bool) (h : Rlt_bool_prop x y b) : boolComparisonView x y b :=
  match h with
  | Rlt_bool_true_ _ _ h => h
  | Rlt_bool_false_ _ _ h => h

example (x y : Real) (b : Bool) (h : Rlt_bool_prop x y b) : boolComparisonView x y b := by
  cases h with
  | Rlt_bool_true_ h | Rlt_bool_false_ h => exact h

example (d u x : Real) (h : x = d) : inbetween d u x loc_Exact := inbetween_Exact d u x h
example (d u x : Real) (c : Ordering) (h : d < x ∧ x < u)
    (hc : Rcompare x ((d + u) / 2) = c) : inbetween d u x (loc_Inexact c) :=
  inbetween_Inexact d u x c h hc

def bracketView (d u x : Real) : location → Prop
  | loc_Exact => x = d
  | loc_Inexact _ => d < x ∧ x < u

example (d u x : Real) (l : location) (h : inbetween d u x l) : bracketView d u x l :=
  match h with
  | inbetween_Exact _ _ _ h => h
  | inbetween_Inexact _ _ _ _ h _ => h

example (d u x : Real) (l : location) (h : inbetween d u x l) : bracketView d u x l := by
  cases h with
  | inbetween_Exact h => exact h
  | inbetween_Inexact _ h _ => exact h

-- Preserve the source opacity, rather than reducing real comparison by rfl.
example : Rcompare 0 0 = .eq := by
  fail_if_success rfl
  exact Rcompare_Eq 0 0 rfl

-- Premise order matters: inbetween_spec has no separate d < u premise.
example (d u x : Real) (h : d ≤ x ∧ x < u) :
    inbetween d u x (inbetween_loc d u x) := inbetween_spec d u x h
example (d u : Real) (hdu : d < u) (x : Real) (l : location) (h : inbetween d u x l) :
    d ≤ x ∧ x < u := inbetween_bounds d u hdu x l h
example (beta : radix) (e m1 m2 : Int) (h : m1 < m2) :
    F2R (Float beta m1 e) < F2R (Float beta m2 e) := F2R_lt beta e m1 m2 h
example (beta : radix) (m1 m2 e : Int) (h : m1 ≤ m2) :
    F2R (Float beta m1 e) ≤ F2R (Float beta m2 e) := F2R_le beta m1 m2 e h
example (beta : radix) (fexp : Int → Int) (f : float beta)
    (h : canonical beta fexp f) : generic_format beta fexp (F2R f) :=
  generic_format_canonical beta fexp f h

-- None of these facts is silently added to global simp.
example (beta : radix) (m e : Int) : F2R (Float beta (-m) e) = -F2R (Float beta m e) := by
  fail_if_success simp
  exact F2R_Zopp beta m e

private theorem halfBracket (m : Int) : inbetween_int m ((m : Real) + 1 / 2) (loc_Inexact .eq) := by
  apply inbetween_Inexact
  · push_cast
    constructor <;> linarith
  · apply Rcompare_Eq
    push_cast
    ring

private theorem quarterBracket (m : Int) : inbetween_int m ((m : Real) + 1 / 4) (loc_Inexact .lt) := by
  apply inbetween_Inexact
  · push_cast
    constructor <;> linarith
  · apply Rcompare_Lt
    push_cast
    linarith

private theorem threeQuarterBracket (m : Int) :
    inbetween_int m ((m : Real) + 3 / 4) (loc_Inexact .gt) := by
  apply inbetween_Inexact
  · push_cast
    constructor <;> linarith
  · apply Rcompare_Gt
    push_cast
    linarith

example : Zfloor (5 / 2) = 2 ∧ Zceil (5 / 2) = 3 ∧ Ztrunc (5 / 2) = 2 ∧
    ZnearestE (5 / 2) = 2 ∧ ZnearestA (5 / 2) = 3 := by
  have h : inbetween_int 2 (5 / 2) (loc_Inexact .eq) := by convert halfBracket 2 using 1; norm_num
  exact ⟨inbetween_int_DN _ _ _ h, inbetween_int_UP _ _ _ h,
    inbetween_int_ZR _ _ _ h, inbetween_int_NE _ _ _ h, inbetween_int_NA _ _ _ h⟩

example : Zfloor (-5 / 2) = -3 ∧ Zceil (-5 / 2) = -2 ∧ Ztrunc (-5 / 2) = -2 ∧
    ZnearestE (-5 / 2) = -2 ∧ ZnearestA (-5 / 2) = -3 := by
  have h : inbetween_int 2 |(-5 / 2 : Real)| (loc_Inexact .eq) := by
    convert halfBracket 2 using 1; norm_num
  have hs : Rlt_bool (-5 / 2) 0 = true := Rlt_bool_true _ _ (by norm_num)
  have h1 := inbetween_int_DN_sign _ _ _ h
  have h2 := inbetween_int_UP_sign _ _ _ h
  have h3 := inbetween_int_ZR_sign _ _ _ h
  have h4 := inbetween_int_NE_sign _ _ _ h
  have h5 := inbetween_int_NA_sign _ _ _ h
  rw [hs] at h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩

example : ZnearestE (3 / 2) = 2 ∧ ZnearestE (-3 / 2) = -2 := by
  have hp : inbetween_int 1 (3 / 2) (loc_Inexact .eq) := by convert halfBracket 1 using 1; norm_num
  have hn : inbetween_int (-2) (-3 / 2) (loc_Inexact .eq) := by convert halfBracket (-2) using 1; norm_num
  exact ⟨inbetween_int_NE _ _ _ hp, inbetween_int_NE _ _ _ hn⟩

example : ZnearestE (9 / 4) = 2 ∧ ZnearestE (11 / 4) = 3 ∧
    ZnearestE (-9 / 4) = -2 ∧ ZnearestE (-11 / 4) = -3 := by
  have h1 : inbetween_int 2 (9 / 4) (loc_Inexact .lt) := by convert quarterBracket 2 using 1; norm_num
  have h2 : inbetween_int 2 (11 / 4) (loc_Inexact .gt) := by convert threeQuarterBracket 2 using 1; norm_num
  have h3 : inbetween_int (-3) (-9 / 4) (loc_Inexact .gt) := by convert threeQuarterBracket (-3) using 1; norm_num
  have h4 : inbetween_int (-3) (-11 / 4) (loc_Inexact .lt) := by convert quarterBracket (-3) using 1; norm_num
  exact ⟨inbetween_int_NE _ _ _ h1, inbetween_int_NE _ _ _ h2,
    inbetween_int_NE _ _ _ h3, inbetween_int_NE _ _ _ h4⟩

example (m : Int) (c : Int → Bool) : Znearest c (m : Real) = m :=
  inbetween_int_N c _ m loc_Exact (inbetween_Exact _ _ _ rfl)

example (md : mode) : round_mode md 0 = 0 := by
  have h : inbetween_int 0 |(0 : Real)| loc_Exact := inbetween_Exact _ _ _ (by norm_num)
  rw [round_mode_choice_mode md 0 0 _ h, Rlt_bool_false 0 0 (le_refl _)]
  cases md <;> rfl

example (beta : radix) (fexp : Int → Int) (rnd : Real → Int) (choice : Int → location → Int)
    (hc : ∀ x m l, inbetween_int m x l → rnd x = choice m l) (x : Real) (m : Int) (l : location) :
    let e := cexp beta fexp x
    inbetween_float beta m e x l → round beta fexp rnd x = F2R (Float beta (choice m l) e) :=
  inbetween_float_round beta fexp rnd choice hc x m l

example : digits2_Pnat 1 = 0 ∧ digits2_Pnat 8 = 3 ∧ digits2_Pnat 15 = 3 := by decide +kernel
example (m : positive) : let d := digits2_Pnat m; (2 : Int)^d ≤ m.toInt ∧ m.toInt < 2^(d+1) :=
  digits2_Pnat_correct m

-- No precision assumption is introduced for these source theorems.
example (p e : Int) (s : Bool) (m : positive) (ex : Int)
    (h : canonical_mantissa p e m ex = true) :
    canonical radix2 (Coq.Floats.SpecFloat.fexp p e) (Float radix2 (cond_Zopp s m.toInt) ex) :=
  canonical_canonical_mantissa p e s m ex h
example (p e : Int) (x : binary_float p e) :
    generic_format radix2 (Coq.Floats.SpecFloat.fexp p e) (B2R x) := generic_format_B2R p e x
example (p e : Int) (m : positive) (ex : Int) (h : bounded p e m ex = true) :
    F2R (Float radix2 m.toInt ex) < bpow radix2 e := bounded_lt_emax p e m ex h

example (p e : Int) (hp : Flocq.Core.FLX.Prec_gt_0 p) (he : Prec_lt_emax p e)
    (m : positive) (ex : Int)
    (hc : canonical radix2 (Coq.Floats.SpecFloat.fexp p e) (Float radix2 m.toInt ex))
    (hb : F2R (Float radix2 m.toInt ex) < bpow radix2 e) : bounded p e m ex = true :=
  bounded_canonical_lt_emax p e hp he m ex hc hb

example : ∀ (beta : radix) (fe : Int → Int) (m e : Int),
    (m ≠ 0 → cexp beta fe (F2R (Float beta m e)) ≤ e) →
    generic_format beta fe (F2R (Float beta m e)) := generic_format_F2R
example : ∀ (beta : radix) (f1 f2 : Int → Int) (x : Real),
    (x ≠ 0 → f2 (mag beta x : Int) ≤ f1 (mag beta x : Int)) →
    generic_format beta f1 x → generic_format beta f2 x := generic_inclusion_mag
example : ∀ (p e : Int) (x : binary_float p e),
    |B2R x| < bpow radix2 e := abs_B2R_lt_emax
example : ∀ (p e : Int) (x : Flocq.IEEE754.Binary.binary_float p e),
    generic_format radix2 (Coq.Floats.SpecFloat.fexp p e)
      (Flocq.IEEE754.Binary.B2R p e x) := Flocq.IEEE754.Binary.generic_format_B2R
example : ∀ (p e : Int) (x : Flocq.IEEE754.Binary.binary_float p e),
    |Flocq.IEEE754.Binary.B2R p e x| < bpow radix2 e := Flocq.IEEE754.Binary.abs_B2R_lt_emax

#print axioms generic_format_F2R
#print axioms generic_inclusion_mag
#print axioms Flocq.IEEE754.Binary.abs_B2R_lt_emax
#print axioms Rcompare_spec
#print axioms inbetween_float_NE_sign
#print axioms round_mode_choice_mode
#print axioms generic_format_B2R
#print axioms bounded_canonical_lt_emax

end FlocqRoundingFoundationTests
