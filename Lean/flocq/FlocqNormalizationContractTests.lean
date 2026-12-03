import FlocqNormalizationTests
import Lean.Elab.Command

namespace FlocqNormalizationContractTests
open Coq.Numbers.BinNums Coq.Floats.SpecFloat
open Flocq.Core.Zaux Flocq.Core.Raux Flocq.Core.Defs Flocq.Core.FLX
open Flocq.Core.Digits Flocq.Core.Generic_fmt Flocq.Core.Float_prop
open Flocq.Calc.Bracket hiding location
open Flocq.IEEE754.BinarySingleNaN

example (b : Bool) (m : Real) : cond_Ropp b m = if b then -m else m := rfl
example (b : Bool) (m : Int) : (cond_Zopp b m : Real) = cond_Ropp b (m : Real) :=
  IZR_cond_Zopp b m
example (b : Bool) (m : Real) : |cond_Ropp b m| = |m| := abs_cond_Ropp b m
example (m : Real) : cond_Ropp (Rlt_bool m 0) m = |m| := cond_Ropp_Rlt_bool m
example (x : Real) (s : Bool) : 0 < x → Rlt_bool (cond_Ropp s x) 0 = s :=
  Rlt_bool_cond_Ropp x s
example (b : Bool) (x : Real) : cond_Ropp b (cond_Ropp b x) = x :=
  cond_Ropp_involutive b x
example (b : Bool) (x y : Real) : cond_Ropp b x = cond_Ropp b y → x = y :=
  cond_Ropp_inj b x y
example (b : Bool) (x y : Real) : cond_Ropp b (x * y) = cond_Ropp b x * y :=
  cond_Ropp_mult_l b x y
example (b : Bool) (x y : Real) : cond_Ropp b (x * y) = x * cond_Ropp b y :=
  cond_Ropp_mult_r b x y
example (b : Bool) (x y : Real) : cond_Ropp b (x + y) = cond_Ropp b x + cond_Ropp b y :=
  cond_Ropp_plus b x y
example (beta : radix) (b : Bool) (m e : Int) :
    F2R (Float beta (cond_Zopp b m) e) = cond_Ropp b (F2R (Float beta m e)) :=
  F2R_cond_Zopp beta b m e

example (beta : radix) (p nb pow : Int) : Zdigits_aux beta p nb pow 0 = nb := rfl
example (beta : radix) (p nb pow : Int) (n : Nat) :
    Zdigits_aux beta p nb pow (n + 1) =
      if p < pow then nb else Zdigits_aux beta p (nb + 1) (beta.radix_val * pow) n := rfl
example (beta : radix) : Zdigits beta 0 = 0 := rfl
example (beta : radix) (p : positive) :
    Zdigits beta p.toInt = Zdigits_aux beta p.toInt 1 beta.radix_val (digits2_Pnat p) := by
  simp only [Zdigits, ne_of_gt p.toInt_pos, ↓reduceIte,
    show p.toInt.natAbs = p.toNat from rfl, positive.ofNat_toNat]
  rfl
example (m : positive) : ((digits2_Pnat m + 1 : Nat) : Int) = Zdigits radix2 m.toInt :=
  Z_of_nat_S_digits2_Pnat m
example (m : positive) : (digits2_pos m).toInt = Zdigits radix2 m.toInt := Zpos_digits2_pos m
example (beta : radix) (m : Int) : Zdigits beta |m| = Zdigits beta m := Zdigits_abs beta m
example (beta : radix) (m : Int) : Zdigits beta (-m) = Zdigits beta m := Zdigits_opp beta m
example (m : Int) : Zdigits2 m = Zdigits radix2 m := Zdigits2_Zdigits m

example (mx : positive) (ex e : Int) : e ≤ ex →
    let (mx', ex') := shl_align mx ex e
    F2R (Float radix2 mx'.toInt e) = F2R (Float radix2 mx.toInt ex) ∧ ex' = e :=
  shl_align_correct' mx ex e
example (mx : positive) (ex ex' : Int) :
    let (mx', ex'') := shl_align mx ex ex'
    F2R (Float radix2 mx.toInt ex) = F2R (Float radix2 mx'.toInt ex'') ∧ ex'' ≤ ex' :=
  shl_align_correct mx ex ex'
example (mx : positive) (ex ex' : Int) : ex' ≤ ex → (shl_align mx ex ex').2 = ex' :=
  snd_shl_align mx ex ex'
example (p e : Int) (hp : Prec_gt_0 p) (he : Prec_lt_emax p e) (md : mode) (s : Bool) :
    valid_binary p e (binary_overflow p e md s) = true := binary_overflow_correct p e hp he md s
example (x : Real) (mrs : shr_record) (e : Int) : 0 ≤ mrs.shr_m →
    inbetween_float radix2 mrs.shr_m e x (loc_of_shr_record mrs) →
    inbetween_float radix2 (shr_1 mrs).shr_m (e + 1) x (loc_of_shr_record (shr_1 mrs)) :=
  inbetween_shr_1 x mrs e
example (mrs : shr_record) : 0 ≤ mrs.shr_m →
    0 ≤ (shr_1 mrs).shr_m ∧
      (2 * (shr_1 mrs).shr_m ≤ mrs.shr_m ∧ mrs.shr_m < 2 * ((shr_1 mrs).shr_m + 1)) :=
  le_shr1_le mrs
example (x : Real) (m e : Int) (l : location) (n : Int) : 0 ≤ m →
    inbetween_float radix2 m e x l →
    let (mrs, e') := shr (shr_record_of_loc m l) e n
    inbetween_float radix2 mrs.shr_m e' x (loc_of_shr_record mrs) := inbetween_shr x m e l n
example (p e : Int) (hp : Prec_gt_0 p) (he : Prec_lt_emax p e)
    (md : mode) (s : Bool) (m : positive) (ex : Int) :
    is_nan_SF (Flocq.IEEE754.BinarySingleNaN.binary_round p e md s m ex) = false :=
  is_nan_binary_round p e hp he md s m ex

example (p e : Int) (hp : Prec_gt_0 p) (he : Prec_lt_emax p e)
    (md : mode) (ex : Int) (s : Bool) :
    Flocq.IEEE754.BinarySingleNaN.binary_normalize p e hp he md 0 ex s = B754_zero s := rfl
example (p e : Int) (hp : Prec_gt_0 p) (he : Prec_lt_emax p e)
    (md : mode) (n : Nat) (ex : Int) (s : Bool) :
    Flocq.IEEE754.BinarySingleNaN.binary_normalize p e hp he md (.ofNat (n + 1)) ex s =
      SF2B (Flocq.IEEE754.BinarySingleNaN.binary_round p e md false (positive.ofNat (n + 1)) ex)
        (binary_round_correct p e hp he md false (positive.ofNat (n + 1)) ex).1 := rfl
example (p e : Int) (hp : Prec_gt_0 p) (he : Prec_lt_emax p e)
    (md : mode) (n : Nat) (ex : Int) (s : Bool) :
    Flocq.IEEE754.BinarySingleNaN.binary_normalize p e hp he md (.negSucc n) ex s =
      SF2B (Flocq.IEEE754.BinarySingleNaN.binary_round p e md true (positive.ofNat (n + 1)) ex)
        (binary_round_correct p e hp he md true (positive.ofNat (n + 1)) ex).1 := rfl
example (p e : Int) (hp : Prec_gt_0 p) (he : Prec_lt_emax p e)
    (md : mode) (m ex : Int) (s : Bool) :
    is_nan (Flocq.IEEE754.BinarySingleNaN.binary_normalize p e hp he md m ex s) = false :=
  is_nan_binary_normalize p e hp he md m ex s

open Lean Elab Command in
run_cmd do
  let names : Array Name := #[``Zdigits_aux, ``Zdigits, ``Z_of_nat_S_digits2_Pnat,
    ``Zpos_digits2_pos, ``Zdigits_abs, ``Zdigits_opp, ``Zdigits2_Zdigits,
    ``cond_Ropp, ``IZR_cond_Zopp, ``abs_cond_Ropp, ``cond_Ropp_Rlt_bool,
    ``Rlt_bool_cond_Ropp, ``cond_Ropp_involutive, ``cond_Ropp_inj,
    ``cond_Ropp_mult_l, ``cond_Ropp_mult_r, ``cond_Ropp_plus, ``F2R_cond_Zopp,
    ``shl_align_correct', ``shl_align_correct, ``snd_shl_align, ``shl_align_fexp_correct,
    ``binary_overflow_correct, ``inbetween_shr_1, ``le_shr1_le, ``inbetween_shr,
    ``binary_fit_aux_correct, ``binary_round_aux_correct', ``binary_round_aux_correct,
    ``binary_round_correct, ``is_nan_binary_round,
    ``Flocq.IEEE754.BinarySingleNaN.binary_normalize, ``binary_normalize_correct,
    ``is_nan_binary_normalize]
  let defs : Array Name := #[``Zdigits_aux, ``Zdigits, ``cond_Ropp,
    ``Flocq.IEEE754.BinarySingleNaN.binary_normalize]
  for name in names do
    let ci ← getConstInfo name
    unless ci.levelParams.isEmpty do throwError "Unexpected universe parameters: {name}"
    match ci with
    | .defnInfo _ => unless defs.contains name do throwError "Unexpected definition: {name}"
    | .thmInfo _ => if defs.contains name then throwError "Expected transparent definition: {name}"
    | _ => throwError "Unexpected declaration kind: {name}"
    let mut type := ci.type
    let mut count := 0
    repeat
      match type with
      | .forallE binder _ body info =>
        unless info == .default do throwError "Unexpected implicit argument: {name}.{binder}"
        type := body
        count := count + 1
      | _ => break
    for ax in (← liftCoreM (Lean.collectAxioms name)) do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom in {name}: {ax}"
    logInfo m!"{name}: kind, opacity, axioms, universes and {count} explicit binders checked."

end FlocqNormalizationContractTests
