import Flocq.IEEE754.BinarySingleNaN
import Lean.Util.CollectAxioms

/-! Exact source contracts, kernel evaluation, and axiom checks for steps 1--3.
The paired Coq contracts live in tests/FlocqIntegerOracle.v. -/
namespace FlocqNormalizationTests

open Coq.Numbers.BinNums Coq.Floats.SpecFloat
open Flocq.Core.Zaux Flocq.Core.Raux Flocq.Core.Defs Flocq.Core.FLX
open Flocq.Core.Digits Flocq.Core.Generic_fmt
open Flocq.Calc.Bracket hiding location
open Flocq.IEEE754.BinarySingleNaN

example (p e : Int) (hp : Prec_gt_0 p) (he : Prec_lt_emax p e)
    (md : mode) (s : Bool) (m : positive) (ex : Int)
    (hc : canonical_mantissa p e m ex = true) :
    let x := SF2R radix2 (S754_finite s m ex)
    let z := binary_fit_aux p e md s m ex
    valid_binary p e z = true ∧
    if Rlt_bool |x| (bpow radix2 e) then
      SF2R radix2 z = x ∧ is_finite_SF z = true ∧ sign_SF z = s
    else z = binary_overflow p e md s :=
  binary_fit_aux_correct p e hp he md s m ex hc

example (p e : Int) (hp : Prec_gt_0 p) (he : Prec_lt_emax p e)
    (md : mode) (x : Real) (m ex : Int) (l : location)
    (hx : x ≠ 0) (hl : inbetween_float radix2 m ex |x| l)
    (hex : ex ≤ cexp radix2 (fexp p e) x) :
    let z := Flocq.IEEE754.BinarySingleNaN.binary_round_aux p e md (Rlt_bool x 0) m ex l
    valid_binary p e z = true ∧
    if Rlt_bool |round radix2 (fexp p e) (round_mode md) x| (bpow radix2 e) then
      SF2R radix2 z = round radix2 (fexp p e) (round_mode md) x ∧
      is_finite_SF z = true ∧ sign_SF z = Rlt_bool x 0
    else z = binary_overflow p e md (Rlt_bool x 0) :=
  binary_round_aux_correct' p e hp he md x m ex l hx hl hex

example (p e : Int) (hp : Prec_gt_0 p) (he : Prec_lt_emax p e)
    (md : mode) (x : Real) (m : positive) (ex : Int) (l : location)
    (hl : inbetween_float radix2 m.toInt ex |x| l)
    (hex : ex ≤ fexp p e (Zdigits radix2 m.toInt + ex)) :
    let z := Flocq.IEEE754.BinarySingleNaN.binary_round_aux p e md (Rlt_bool x 0) m.toInt ex l
    valid_binary p e z = true ∧
    if Rlt_bool |round radix2 (fexp p e) (round_mode md) x| (bpow radix2 e) then
      SF2R radix2 z = round radix2 (fexp p e) (round_mode md) x ∧
      is_finite_SF z = true ∧ sign_SF z = Rlt_bool x 0
    else z = binary_overflow p e md (Rlt_bool x 0) :=
  binary_round_aux_correct p e hp he md x m ex l hl hex

example (p e : Int) (m : positive) (ex : Int) :
    let (m', ex') := shl_align_fexp p e m ex
    F2R (Float radix2 m.toInt ex) = F2R (Float radix2 m'.toInt ex') ∧
      ex' ≤ fexp p e (Zdigits radix2 m'.toInt + ex') :=
  shl_align_fexp_correct p e m ex

example (p e : Int) (hp : Prec_gt_0 p) (he : Prec_lt_emax p e)
    (md : mode) (s : Bool) (m : positive) (ex : Int) :
    let z := Flocq.IEEE754.BinarySingleNaN.binary_round p e md s m ex
    valid_binary p e z = true ∧
    let x := F2R (Float radix2 (cond_Zopp s m.toInt) ex)
    if Rlt_bool |round radix2 (fexp p e) (round_mode md) x| (bpow radix2 e) then
      SF2R radix2 z = round radix2 (fexp p e) (round_mode md) x ∧
      is_finite_SF z = true ∧ sign_SF z = s
    else z = binary_overflow p e md s :=
  binary_round_correct p e hp he md s m ex

example (p e : Int) (hp : Prec_gt_0 p) (he : Prec_lt_emax p e)
    (md : mode) (m ex : Int) (szero : Bool) :
    let x := F2R (Float radix2 m ex)
    let z := Flocq.IEEE754.BinarySingleNaN.binary_normalize p e hp he md m ex szero
    if Rlt_bool |round radix2 (fexp p e) (round_mode md) x| (bpow radix2 e) then
      B2R z = round radix2 (fexp p e) (round_mode md) x ∧ is_finite z = true ∧
      Bsign z = (match Rcompare x 0 with | .eq => szero | .lt => true | .gt => false)
    else B2SF z = binary_overflow p e md (Rlt_bool x 0) :=
  binary_normalize_correct p e hp he md m ex szero

-- Noncomputable reals occur only in erased proof fields, not the result algorithm.
private def norm (md : mode) (m ex : Int) (s : Bool := false) : spec_float :=
  B2SF (Flocq.IEEE754.BinarySingleNaN.binary_normalize 3 4 ⟨by decide⟩ ⟨by decide⟩ md m ex s)

example : norm mode_NE 0 100 true = S754_zero true := by decide +kernel
example : norm mode_UP 0 (-100) false = S754_zero false := by decide +kernel
example : norm mode_NE 1 0 = S754_finite false 4 (-2) := by decide +kernel
example : norm mode_NE (-1) 0 = S754_finite true 4 (-2) := by decide +kernel
example : norm mode_NE 1 (-5) = S754_zero false := by decide +kernel
example : norm mode_NA 1 (-5) = S754_finite false 1 (-4) := by decide +kernel
example : norm mode_NE (-1) (-5) = S754_zero true := by decide +kernel
example : norm mode_NA (-1) (-5) = S754_finite true 1 (-4) := by decide +kernel
example : norm mode_DN (-1) (-100) = S754_finite true 1 (-4) := by decide +kernel
example : norm mode_UP 1 (-100) = S754_finite false 1 (-4) := by decide +kernel
example : norm mode_ZR (-1) (-100) = S754_zero true := by decide +kernel
example : norm mode_NE 9 (-3) = S754_finite false 4 (-2) := by decide +kernel
example : norm mode_NE 11 (-3) = S754_finite false 6 (-2) := by decide +kernel
example : norm mode_NA 9 (-3) = S754_finite false 5 (-2) := by decide +kernel
example : norm mode_NE 15 (-3) = S754_finite false 4 (-1) := by decide +kernel
example : norm mode_NE 15 0 = S754_infinity false := by decide +kernel
example : norm mode_NE (-15) 0 = S754_infinity true := by decide +kernel
example : norm mode_ZR 15 0 = S754_finite false 7 1 := by decide +kernel
example : norm mode_DN 100 0 = S754_finite false 7 1 := by decide +kernel
example : norm mode_UP 100 0 = S754_infinity false := by decide +kernel
example : norm mode_DN (-100) 0 = S754_infinity true := by decide +kernel
example : norm mode_UP (-100) 0 = S754_finite true 7 1 := by decide +kernel
example : norm mode_NA (-100) 0 = S754_infinity true := by decide +kernel

example : B2SF (Flocq.IEEE754.BinarySingleNaN.binary_normalize
    1 2 ⟨by decide⟩ ⟨by decide⟩ mode_NE 3 0 false) = S754_infinity false := by decide +kernel
example : B2SF (Flocq.IEEE754.BinarySingleNaN.binary_normalize
    1 2 ⟨by decide⟩ ⟨by decide⟩ mode_ZR 3 0 false) = S754_finite false 1 1 := by decide +kernel

-- The computed result retains the finite constructor and its checked range proof.
example (p e : Int) (hp : Prec_gt_0 p) (he : Prec_lt_emax p e)
    (md : mode) (m ex : Int) (s : Bool) :
    valid_binary p e (B2SF (Flocq.IEEE754.BinarySingleNaN.binary_normalize p e hp he md m ex s)) = true :=
  valid_binary_B2SF p e _

example (p e : Int) (hp : Prec_gt_0 p) (he : Prec_lt_emax p e)
    (md : mode) (m ex : Int) (s : Bool) :
    is_nan (Flocq.IEEE754.BinarySingleNaN.binary_normalize p e hp he md m ex s) = false :=
  is_nan_binary_normalize p e hp he md m ex s

example : Zdigits (Build_radix 10 (by decide)) 999 = 3 := by decide +kernel
example : Zdigits (Build_radix 10 (by decide)) (-1000) = 4 := by decide +kernel
example : Zdigits radix2 0 = 0 := by decide +kernel
example (m : Int) : Zdigits2 m = Zdigits radix2 m := Zdigits2_Zdigits m

#print axioms binary_fit_aux_correct
#print axioms binary_round_aux_correct'
#print axioms binary_round_aux_correct
#print axioms shl_align_fexp_correct
#print axioms binary_round_correct
#print axioms Flocq.IEEE754.BinarySingleNaN.binary_normalize
#print axioms binary_normalize_correct

end FlocqNormalizationTests
