import Flocq.IEEE754.Bits
import Lean.Util.CollectAxioms

/-! Source-shaped contracts and executable boundary tests for `Bits.v`.
The unrestricted definitions are tested separately from the bounded inverse
theorems: Coq does not reduce arbitrary input integers modulo the word size. -/
namespace FlocqBitsSourceTests

open Coq.Numbers.BinNums Coq.Floats.SpecFloat
open Flocq.IEEE754.Binary Flocq.IEEE754.Bits

private abbrev p2 (e : Int) : Int := if e < 0 then 0 else 2 ^ e.toNat

example : binary32 = binary_float 24 128 := rfl
example : binary64 = binary_float 53 1024 := rfl
example : DecidableEq binary32 := inferInstance
example : DecidableEq binary64 := inferInstance
example (x y : binary32) : Decidable (x = y) := inferInstance
example (x y : binary64) : Decidable (x = y) := inferInstance

example (mw ew : Int) (s : Bool) (m e : Int)
    (hm : 0 ≤ m ∧ m < p2 mw) (he : 0 ≤ e ∧ e < p2 ew) :
    0 ≤ join_bits mw ew s m e ∧ join_bits mw ew s m e < p2 (mw + ew + 1) :=
  join_bits_range mw ew s m e hm he

example (mw ew : Int) (s : Bool) (m e : Int)
    (hm : 0 ≤ m ∧ m < p2 mw) (he : 0 ≤ e ∧ e < p2 ew) :
    split_bits mw ew (join_bits mw ew s m e) = ((s, m), e) :=
  split_join_bits mw ew s m e hm he

example (mw ew : Int) (Hmw : 0 < mw) (Hew : 0 < ew)
    (x : Int) (hx : 0 ≤ x ∧ x < p2 (mw + ew + 1)) :
    let ((s, m), e) := split_bits mw ew x
    join_bits mw ew s m e = x :=
  join_split_bits mw ew Hmw Hew x hx

example (mw ew : Int) (Hmw : 0 < mw) (Hew : 0 < ew)
    (x y : Int) (hx : 0 ≤ x ∧ x < p2 (mw + ew + 1))
    (hy : 0 ≤ y ∧ y < p2 (mw + ew + 1))
    (h : split_bits mw ew x = split_bits mw ew y) : x = y :=
  split_bits_inj mw ew Hmw Hew x y hx hy h

example (mw ew : Int) (Hmw : 0 < mw) (Hew : 0 < ew)
    (x : binary_float (mw + 1) (p2 (ew - 1))) :
    split_bits mw ew (bits_of_binary_float mw ew x) = split_bits_of_binary_float mw ew x :=
  split_bits_of_binary_float_correct mw ew Hmw Hew x

example (mw ew : Int) (Hmw : 0 < mw) (Hew : 0 < ew)
    (x : binary_float (mw + 1) (p2 (ew - 1))) :
    0 ≤ bits_of_binary_float mw ew x ∧ bits_of_binary_float mw ew x < p2 (mw + ew + 1) :=
  bits_of_binary_float_range mw ew Hmw Hew x

example (mw ew : Int) (Hmw : 0 < mw) (Hew : 0 < ew)
    (Hmax : mw + 1 < p2 (ew - 1)) (x : Int) :
    Flocq.IEEE754.Binary.valid_binary (mw + 1) (p2 (ew - 1))
      (binary_float_of_bits_aux mw ew x) = true :=
  binary_float_of_bits_aux_correct mw ew Hmw Hew Hmax x

example (mw ew : Int) (Hmw : 0 < mw) (Hew : 0 < ew)
    (Hmax : mw + 1 < p2 (ew - 1)) (x : binary_float (mw + 1) (p2 (ew - 1))) :
    binary_float_of_bits mw ew Hmw Hew Hmax (bits_of_binary_float mw ew x) = x :=
  binary_float_of_bits_of_binary_float mw ew Hmw Hew Hmax x

example (mw ew : Int) (Hmw : 0 < mw) (Hew : 0 < ew)
    (Hmax : mw + 1 < p2 (ew - 1)) (x : Int)
    (hx : 0 ≤ x ∧ x < p2 (mw + ew + 1)) :
    bits_of_binary_float mw ew (binary_float_of_bits mw ew Hmw Hew Hmax x) = x :=
  bits_of_binary_float_of_bits mw ew Hmw Hew Hmax x hx

-- Definition equations remain transparent and proof-carrying.
example (mw ew : Int) (s : Bool) (m e : Int) :
    join_bits mw ew s m e =
      (if mw < 0 then ((if s then p2 ew else 0) + e) / 2 ^ (-mw).toNat
       else ((if s then p2 ew else 0) + e) * 2 ^ mw.toNat) + m := rfl

example (mw ew x : Int) :
    split_bits mw ew x = ((decide (p2 mw * p2 ew ≤ x), x % p2 mw), (x / p2 mw) % p2 ew) := rfl

example (mw ew : Int) (Hmw : 0 < mw) (Hew : 0 < ew)
    (Hmax : mw + 1 < p2 (ew - 1)) (x : Int) :
    binary_float_of_bits mw ew Hmw Hew Hmax x =
      FF2B (mw + 1) (p2 (ew - 1)) (binary_float_of_bits_aux mw ew x)
        (binary_float_of_bits_aux_correct mw ew Hmw Hew Hmax x) := rfl

example : join_bits (-1) 3 false 5 (-7) = 1 := by decide +kernel
example : join_bits (-1) 3 true 5 (-15) = 1 := by decide +kernel
example : join_bits 2 (-3) true 1 4 = 17 := by decide +kernel
example : split_bits (-1) 3 13 = ((true, 13), 0) := by decide +kernel
example : split_bits 2 (-1) 13 = ((true, 1), 3) := by decide +kernel
example : split_bits 2 3 (-1) = ((false, 3), 7) := by decide +kernel
example : split_bits 2 3 64 = ((true, 0), 0) := by decide +kernel

-- All bit patterns in the smallest format satisfying the source hypotheses.
example : (List.range 32).all (fun n =>
    bits_of_binary_float 1 3 (binary_float_of_bits 1 3
      (by decide) (by decide) (by decide) n) == (n : Int)) = true := by decide +kernel

example : B2FF 24 128 (b32_of_bits 0) = F754_zero false := by decide +kernel
example : B2FF 24 128 (b32_of_bits 2147483648) = F754_zero true := by decide +kernel
example : B2FF 24 128 (b32_of_bits 1) = F754_finite false 1 (-149) := by decide +kernel
example : B2FF 24 128 (b32_of_bits 8388607) =
    F754_finite false 8388607 (-149) := by decide +kernel
example : B2FF 24 128 (b32_of_bits 8388608) =
    F754_finite false 8388608 (-149) := by decide +kernel
example : B2FF 24 128 (b32_of_bits 1065353216) =
    F754_finite false 8388608 (-23) := by decide +kernel
example : B2FF 24 128 (b32_of_bits 2139095039) =
    F754_finite false 16777215 104 := by decide +kernel
example : B2FF 24 128 (b32_of_bits 2139095040) = F754_infinity false := by decide +kernel
example : B2FF 24 128 (b32_of_bits 4286578688) = F754_infinity true := by decide +kernel
example : B2FF 24 128 (b32_of_bits 2139095041) = F754_nan false 1 := by decide +kernel
example : B2FF 24 128 (b32_of_bits 2143289344) = F754_nan false 4194304 := by decide +kernel
example : B2FF 24 128 (b32_of_bits 4294967295) = F754_nan true 8388607 := by decide +kernel
example : B2FF 24 128 (b32_of_bits (-1)) = F754_nan false 8388607 := by decide +kernel
example : B2FF 24 128 (b32_of_bits 4294967296) = F754_zero true := by decide +kernel

example : B2FF 53 1024 (b64_of_bits 1) = F754_finite false 1 (-1074) := by decide +kernel
example : B2FF 53 1024 (b64_of_bits 4503599627370496) =
    F754_finite false 4503599627370496 (-1074) := by decide +kernel
example : B2FF 53 1024 (b64_of_bits 4607182418800017408) =
    F754_finite false 4503599627370496 (-52) := by decide +kernel
example : B2FF 53 1024 (b64_of_bits 9218868437227405311) =
    F754_finite false 9007199254740991 971 := by decide +kernel
example : B2FF 53 1024 (b64_of_bits 9218868437227405312) = F754_infinity false := by decide +kernel
example : B2FF 53 1024 (b64_of_bits 18442240474082181120) = F754_infinity true := by decide +kernel
example : B2FF 53 1024 (b64_of_bits 9218868437227405313) = F754_nan false 1 := by decide +kernel
example : B2FF 53 1024 (b64_of_bits 18446744073709551615) =
    F754_nan true 4503599627370495 := by decide +kernel

-- NaN policies retain sign/payload, with left-to-right source precedence.
example : bits_of_b32 default_nan_pl32.1 = 2143289344 := by decide +kernel
example : bits_of_b64 default_nan_pl64.1 = 9221120237041090560 := by decide +kernel
example : bits_of_b32 (unop_nan_pl32 (b32_of_bits 4294967295)).1 = 4294967295 := by decide +kernel
example : bits_of_b32 (binop_nan_pl32 (b32_of_bits 4294967295) (b32_of_bits 2139095041)).1 =
    4294967295 := by decide +kernel
example : bits_of_b32 (binop_nan_pl32 (b32_of_bits 0) (b32_of_bits 2139095041)).1 =
    2139095041 := by decide +kernel
example : bits_of_b32 (ternop_nan_pl32 (b32_of_bits 0) (b32_of_bits 0)
    (b32_of_bits 4294967295)).1 = 4294967295 := by decide +kernel
example : bits_of_b32 (b32_opp (b32_of_bits 4294967295)) = 4294967295 := by decide +kernel

example (x : binary32) : b32_of_bits (bits_of_b32 x) = x :=
  binary_float_of_bits_of_binary_float 23 8 (by decide) (by decide) (by decide) x
example (x : binary64) : b64_of_bits (bits_of_b64 x) = x :=
  binary_float_of_bits_of_binary_float 52 11 (by decide) (by decide) (by decide) x

#print axioms binary_float_of_bits_aux_correct
#print axioms binary_float_of_bits
#print axioms binary_float_of_bits_of_binary_float
#print axioms bits_of_binary_float_of_bits

open Lean Elab Command in
run_cmd do
  for name in #[``binary32, ``binary64] do
    unless (← getEnv).find? name matches some (.defnInfo _) do
      throwError "Expected source type-alias definition: {name}"
    unless ← isReducible name do
      throwError "Source type alias must remain reducible: {name}"
  for name in #[``join_bits_range, ``split_join_bits, ``join_split_bits,
      ``split_bits_inj, ``split_bits_of_binary_float_correct,
      ``bits_of_binary_float_range, ``binary_float_of_bits_aux_correct,
      ``binary_float_of_bits, ``binary_float_of_bits_of_binary_float,
      ``bits_of_binary_float_of_bits] do
    for ax in (← liftCoreM (collectAxioms name)) do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom in {name}: {ax}"

end FlocqBitsSourceTests
