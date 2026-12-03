import Flocq.IEEE754.Binary
import Flocq.Compatibility.SpecFloat
import Lean.Util.CollectAxioms

open Coq.Numbers.BinNums Coq.Floats.SpecFloat
namespace FlocqFoundationTests


example : (positive.xI (positive.xO positive.xH)).toInt = 5 := rfl
example (p : positive) : positive.ofNat p.toNat = p := Coq.Numbers.BinNums.positive.ofNat_toNat p
example (p : positive) : 0 < p.toNat := Coq.Numbers.BinNums.positive.toNat_pos p
example : (positive.ofInt (-3)).toNat = 1 := by decide +kernel

def countPositive : positive → Nat
  | .xI p | .xO p => 1 + countPositive p
  | .xH => 1

def positiveSourcePattern : positive → Bool
  | Coq.Numbers.BinNums.xI _ => true
  | Coq.Numbers.BinNums.xO _ | Coq.Numbers.BinNums.xH => false

def shrSourcePattern : shr_record → Int
  | Build_shr_record m _ _ => m

example : shrSourcePattern ⟨-3, true, false⟩ = -3 := rfl
example (v : shr_record) : shrSourcePattern v = v.shr_m := by
  cases v with
  | Build_shr_record m r s => rfl
example {α : Sort u} (f : α → α) (x : α) : iter_pos f 3 x = f (f (f x)) := rfl
example : True := @iter_pos True id .xH True.intro
example : iter_pos Nat.succ 3 0 = 3 := rfl
example (A : Type u) : @iter_pos (Type u) id .xH A = A := rfl

-- Coq's cumulative Type accepts proof carriers as well as data carriers.
open Flocq.IEEE754.BinarySingleNaN in
example (p e : Int) {T : Sort u} (fz fi : Bool → T) (fn : T)
    (ff : Bool → positive → Int → T) (x : spec_float)
    (hx : valid_binary p e x = true) :
    (match @SF2B p e x hx with
      | B754_zero s => fz s
      | B754_infinity s => fi s
      | B754_nan => fn
      | B754_finite s m e _ => ff s m e) =
    (match x with
      | S754_zero s => fz s
      | S754_infinity s => fi s
      | S754_nan => fn
      | S754_finite s m e => ff s m e) :=
  match_SF2B p e fz fi fn ff x hx

example : True.intro = True.intro :=
  @Flocq.IEEE754.BinarySingleNaN.match_SF2B 3 4 True
    (fun _ => True.intro) (fun _ => True.intro) True.intro
    (fun _ _ _ => True.intro) (S754_zero false) rfl
example : (1 : Nat) = 1 :=
  @Flocq.IEEE754.BinarySingleNaN.match_SF2B 3 4 Nat
    (fun _ => 1) (fun _ => 2) 3 (fun _ _ _ => 4) (S754_zero false) rfl
example (A : Type u) : A = A :=
  @Flocq.IEEE754.BinarySingleNaN.match_SF2B 3 4 (Type u)
    (fun _ => A) (fun _ => A) A (fun _ _ _ => A) (S754_zero false) rfl

example : countPositive 17 = 5 := by decide +kernel
example : shr_1 ⟨-3, false, false⟩ = ⟨-1, true, false⟩ := by decide +kernel
example : shr_1 ⟨0, true, false⟩ = ⟨0, false, true⟩ := rfl
example : shr ⟨7, true, false⟩ 5 (-3) = (⟨7, true, false⟩, 5) := by decide +kernel
example : shr ⟨7, false, false⟩ 5 2 = (⟨1, true, true⟩, 7) := by decide +kernel
example : round_nearest_even 2 (loc_Inexact .eq) = 2 := by decide +kernel
example : round_nearest_even 3 (loc_Inexact .eq) = 4 := by decide +kernel
example : round_nearest_even (-3) (loc_Inexact .eq) = -2 := by decide +kernel

example : binary_normalize 3 4 0 7 true = S754_zero true := by decide +kernel
example : binary_normalize 3 4 1 0 false = S754_finite false 4 (-2) := by decide +kernel
example : binary_normalize 3 4 9 0 false = S754_finite false 4 1 := by decide +kernel
example : binary_normalize 3 4 15 0 false = S754_infinity false := by decide +kernel
example : binary_normalize 3 4 1 (-5) false = S754_zero false := by decide +kernel
example : binary_normalize 3 4 3 (-5) false = S754_finite false 2 (-4) := by decide +kernel
example : binary_normalize 24 128 1 0 false =
    S754_finite false 8388608 (-23) := by decide +kernel
example : binary_normalize 53 1024 1 0 false =
    S754_finite false 4503599627370496 (-52) := by decide +kernel
example : binary_normalize 113 16384 1 0 false =
    S754_finite false 5192296858534827628530496329220096 (-112) := by decide +kernel

-- Flocq's non-NE modes use the source overflow and sign policies.
example : Flocq.IEEE754.BinarySingleNaN.binary_round 3 4 .mode_ZR false 15 0 =
    S754_finite false 7 1 := by decide +kernel
example : Flocq.IEEE754.BinarySingleNaN.binary_round 3 4 .mode_DN true 15 0 =
    S754_infinity true := by decide +kernel
example : Flocq.IEEE754.BinarySingleNaN.binary_round 3 4 .mode_UP true 15 0 =
    S754_finite true 7 1 := by decide +kernel
example : Flocq.IEEE754.BinarySingleNaN.binary_round 3 4 .mode_NA false 9 0 =
    S754_finite false 5 1 := by decide +kernel
example : Flocq.IEEE754.BinarySingleNaN.binary_round 3 4 .mode_UP false 1 (-5) =
    S754_finite false 1 (-4) := by decide +kernel

def one : Flocq.IEEE754.BinarySingleNaN.binary_float 24 128 := Flocq.IEEE754.BinarySingleNaN.B754_finite false 8388608 (-23) (by decide +kernel)
def negativeZero : Flocq.IEEE754.BinarySingleNaN.binary_float 24 128 := Flocq.IEEE754.BinarySingleNaN.B754_zero true

-- Constructors must be actual patterns, with inferred format parameters.
def constructorView {p e : Int} : Flocq.IEEE754.BinarySingleNaN.binary_float p e → Nat
  | Flocq.IEEE754.BinarySingleNaN.B754_zero _ => 0
  | Flocq.IEEE754.BinarySingleNaN.B754_infinity _ => 1
  | Flocq.IEEE754.BinarySingleNaN.B754_nan => 2
  | Flocq.IEEE754.BinarySingleNaN.B754_finite _ m _ _ => m.toNat

example : constructorView one = 8388608 := by decide +kernel
example : Flocq.IEEE754.BinarySingleNaN.B2SF one = S754_finite false 8388608 (-23) := rfl
example : Flocq.IEEE754.BinarySingleNaN.Bsign negativeZero = true := rfl
example : Flocq.IEEE754.BinarySingleNaN.is_nan (Flocq.IEEE754.BinarySingleNaN.B754_nan : Flocq.IEEE754.BinarySingleNaN.binary_float 24 128) = true := rfl
example : Flocq.IEEE754.BinarySingleNaN.SF2B (S754_finite false 8388608 (-23)) (by decide +kernel) = one := rfl
example (p e : Int) (x : Flocq.IEEE754.BinarySingleNaN.binary_float p e) : Flocq.IEEE754.BinarySingleNaN.SF2B' (Flocq.IEEE754.BinarySingleNaN.B2SF x) = x :=
  Flocq.IEEE754.BinarySingleNaN.SF2B'_B2SF p e x
example (p e : Int) (x y : Flocq.IEEE754.BinarySingleNaN.binary_float p e) : Flocq.IEEE754.BinarySingleNaN.B2SF x = Flocq.IEEE754.BinarySingleNaN.B2SF y → x = y :=
  Flocq.IEEE754.BinarySingleNaN.B2SF_inj p e x y
example (p e : Int) (x : Flocq.IEEE754.BinarySingleNaN.binary_float p e) :
    valid_binary p e (Flocq.IEEE754.BinarySingleNaN.B2SF x) = true := Flocq.IEEE754.BinarySingleNaN.valid_binary_B2SF p e x
example (p e : Int) (x : spec_float) (h : valid_binary p e x = true) :
    Flocq.IEEE754.BinarySingleNaN.B2R (Flocq.IEEE754.BinarySingleNaN.SF2B x h) = Flocq.IEEE754.BinarySingleNaN.SF2R Flocq.Core.Zaux.radix2 x := Flocq.IEEE754.BinarySingleNaN.B2R_SF2B p e x h

example (p e : Int) (x : Flocq.IEEE754.BinarySingleNaN.binary_float p e) : constructorView x = constructorView x := by
  cases x <;> rfl

example : Flocq.IEEE754.BinarySingleNaN.Bsign
    (Flocq.IEEE754.BinarySingleNaN.Bopp negativeZero) = false := rfl
example : Flocq.IEEE754.BinarySingleNaN.Beqb one one = true := by decide +kernel
example : Flocq.IEEE754.BinarySingleNaN.Bltb negativeZero one = true := rfl
example : Flocq.IEEE754.BinarySingleNaN.Bcompare
    (Flocq.IEEE754.BinarySingleNaN.B754_nan : Flocq.IEEE754.BinarySingleNaN.binary_float 24 128)
    one = none := rfl

-- Rejection of an invalid finite constructor, not a silent NaN fallback.
example : True := by
  fail_if_success have badPositive : positive := 0
  fail_if_success have bad : Flocq.IEEE754.BinarySingleNaN.binary_float 24 128 :=
    Flocq.IEEE754.BinarySingleNaN.B754_finite false 1 0 (by decide +kernel)
  trivial

def fullView : Flocq.IEEE754.Binary.full_float → Nat
  | Flocq.IEEE754.Binary.F754_zero _ => 0
  | Flocq.IEEE754.Binary.F754_infinity _ => 1
  | Flocq.IEEE754.Binary.F754_nan _ p => p.toNat
  | Flocq.IEEE754.Binary.F754_finite _ p _ => p.toNat

example : fullView (Flocq.IEEE754.Binary.F754_nan true 17) = 17 := by decide +kernel
example : Flocq.IEEE754.Binary.SF2FF (Flocq.IEEE754.Binary.FF2SF (Flocq.IEEE754.Binary.F754_nan true 17)) = Flocq.IEEE754.Binary.F754_nan false .xH := rfl
example (x : Flocq.IEEE754.Binary.full_float) : Flocq.IEEE754.Binary.is_nan_FF x = false → Flocq.IEEE754.Binary.SF2FF (Flocq.IEEE754.Binary.FF2SF x) = x :=
  Flocq.IEEE754.Binary.SF2FF_FF2SF x

#print axioms Coq.Numbers.BinNums.positive.ofNat_toNat
#print axioms binary_normalize
#print axioms iter_pos
#print axioms Flocq.IEEE754.BinarySingleNaN.match_SF2B
#print axioms Flocq.IEEE754.BinarySingleNaN.binary_round
#print axioms Flocq.IEEE754.BinarySingleNaN.B2SF_inj
#print axioms Flocq.IEEE754.BinarySingleNaN.SF2B'_B2SF
#print axioms Flocq.IEEE754.Binary.FF2R_SF2FF
#print axioms Flocq.Compatibility.SpecFloat.binary_round_NE_eq_spec

end FlocqFoundationTests
