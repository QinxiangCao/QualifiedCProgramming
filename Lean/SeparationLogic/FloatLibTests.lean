import SimpleC.SL.FloatLib
import Lean.Util.CollectAxioms
import Mathlib.Tactic.NormNum

namespace FloatLibTests

open SimpleC.SL.FloatLib
open Flocq.IEEE754
open Lean Elab Command

example (x y : fp32) : (x < y) = fp32_lt x y := rfl
example (x y : fp32) : (x ≤ y) = fp32_le x y := rfl
example (x y : fp64) : (x < y) = fp64_lt x y := rfl
example (x y : fp64) : (x ≤ y) = fp64_le x y := rfl
example (x y : fp128) : (x < y) = fp128_lt x y := rfl
example (x y : fp128) : (x ≤ y) = fp128_le x y := rfl

example : fp32 = Binary.binary_float 24 128 := rfl
example : fp64 = Binary.binary_float 53 1024 := rfl
example : fp128 = Binary.binary_float 113 16384 := rfl
example : DecidableEq fp32 := inferInstance
example : DecidableEq fp64 := inferInstance
example : DecidableEq fp128 := inferInstance
example (x y : fp32) : Decidable (x = y) := inferInstance
example (x y : fp64) : Decidable (x = y) := inferInstance
example (x y : fp128) : Decidable (x = y) := inferInstance

example (x y : fp32) : x + y = fp32_add x y ∧ x - y = fp32_sub x y ∧
    x * y = fp32_mul x y ∧ x / y = fp32_div x y ∧ -x = fp32_neg x := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩
example (x y : fp64) : x + y = fp64_add x y ∧ x - y = fp64_sub x y ∧
    x * y = fp64_mul x y ∧ x / y = fp64_div x y ∧ -x = fp64_neg x := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩
example (x y : fp128) : x + y = fp128_add x y ∧ x - y = fp128_sub x y ∧
    x * y = fp128_mul x y ∧ x / y = fp128_div x y ∧ -x = fp128_neg x := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

run_cmd do
  for name in #[``fp32, ``fp64, ``fp128] do
    unless (← getEnv).find? name matches some (.defnInfo _) do
      throwError "Expected source type-alias definition: {name}"
    unless ← isReducible name do
      throwError "Source type alias must remain reducible: {name}"

private def resolveApiDecls (ids : Array Syntax) : CommandElabM (Array Name) :=
  ids.mapM fun id => liftCoreM <| realizeGlobalConstNoOverloadWithInfo id

private def apiTypeHash (names : Array Name) : CommandElabM UInt64 := do
  let env <- getEnv
  let mut result := hash names.size
  for name in names do
    let some info := env.find? name
      | throwError "FloatLib API declaration '{name}' is missing"
    result := mixHash result (mixHash (hash name) (hash info.type))
  pure result

syntax (name := checkFloatLibApiContract)
  "#check_floatlib_api_contract " "[" ident,* "]" " => " num : command

elab_rules : command
  | `(#check_floatlib_api_contract [$ids:ident,*] => $expected:num) => do
      let names <- resolveApiDecls ids
      let some expected := expected.raw.isNatLit?
        | throwErrorAt expected "expected a natural-number API type hash"
      let actual <- apiTypeHash names
      unless actual = expected.toUInt64 do
        throwError "FloatLib API type hash changed: expected {expected}, got {actual}"
      let allowedAxioms := #[``propext, ``Classical.choice, ``Quot.sound]
      for name in names do
        for axiomName in (← collectAxioms name) do
          unless allowedAxioms.contains axiomName do
            throwError "FloatLib declaration '{name}' depends on disallowed axiom '{axiomName}'"
      logInfo m!"FloatLib API contract verified for {names.size} declarations"

#check fp32
#check fp64
#check fp128
#check fp32_nan_payload_valid
#check fp64_nan_payload_valid
#check fp128_nan_payload_valid
#check fp32_unary_nan
#check fp64_binary_nan
#check fp128_binary_nan
#check fp32_to_fp64
#check fp64_to_fp32
#check fp32_to_fp128
#check fp64_to_fp128
#check fp128_to_fp32
#check fp128_to_fp64
#check fp32_add
#check fp32_sub
#check fp32_mul
#check fp32_div
#check fp32_neg
#check fp64_add
#check fp64_sub
#check fp64_mul
#check fp64_div
#check fp64_neg
#check fp128_add
#check fp128_sub
#check fp128_mul
#check fp128_div
#check fp128_neg
#check fp32_isFinite
#check fp64_isNaN
#check fp128_isInf
#check fp32_compare
#check fp64_le
#check fp128_ge
#check fp32_of_bits
#check fp64_of_bits
#check fp128_of_bits
#check bits_of_fp32
#check bits_of_float_value
#check bits_of_float_value_range
#check bits_of_double_value_range
#check bits_of_long_double_value_range
#check fexp32
#check fexp64
#check fexp128
#check rounded32
#check rounded64
#check rounded128
#check in_float32_range
#check in_float64_range
#check in_float128_range
#check rounded32_generic
#check rounded64_generic
#check rounded128_generic
#check fp32_of_real
#check fp64_of_real
#check fp128_of_real
#check fp32_of_Z
#check Z_to_fp64
#check fp32_to_R
#check fp64_to_R
#check fp128_to_R
#check fp32_to_R_total
#check fp64_to_R_total
#check fp128_to_R_total
#check fp128_neg_zero
#check fp32_pos_infinity
#check DBL_MAX
#check LDBL_MIN

#check Flocq.IEEE754.Bplus
#check Flocq.IEEE754.binary_normalize
#check Flocq.IEEE754.bits_of_binary_float
#check Flocq.IEEE754.binary_float_of_bits

#check_floatlib_api_contract [
  fp32, fp64, fp128,
  fp32_nan_payload, fp32_nan_payload_valid,
  fp64_nan_payload, fp64_nan_payload_valid,
  fp128_nan_payload, fp128_nan_payload_valid,
  fp32_nan, fp64_nan, fp128_nan,
  fp32_to_fp64, fp64_to_fp32, fp32_to_fp128,
  fp64_to_fp128, fp128_to_fp32, fp128_to_fp64,
  fp32_unary_nan, fp64_unary_nan, fp128_unary_nan,
  fp32_binary_nan, fp64_binary_nan, fp128_binary_nan,
  fp32_add, fp32_sub, fp32_mul, fp32_div, fp32_neg,
  fp64_add, fp64_sub, fp64_mul, fp64_div, fp64_neg,
  fp128_add, fp128_sub, fp128_mul, fp128_div, fp128_neg,
  fp32_isFinite, fp64_isFinite, fp128_isFinite,
  fp32_isNaN, fp64_isNaN, fp128_isNaN,
  fp32_isInf, fp64_isInf, fp128_isInf,
  fp32_compare, fp64_compare, fp128_compare,
  fp32_eq, fp32_ne, fp32_lt, fp32_le, fp32_gt, fp32_ge,
  fp64_eq, fp64_ne, fp64_lt, fp64_le, fp64_gt, fp64_ge,
  fp128_eq, fp128_ne, fp128_lt, fp128_le, fp128_gt, fp128_ge,
  fp32_of_bits, fp64_of_bits, fp128_of_bits,
  bits_of_fp32, bits_of_fp64, bits_of_fp128,
  bits_of_float_value, bits_of_double_value, bits_of_long_double_value,
  max_unsigned_128,
  bits_of_float_value_range, bits_of_double_value_range,
  bits_of_long_double_value_range,
  fexp32, fexp64, fexp128,
  rounded32, rounded64, rounded128,
  in_float32_range, in_float64_range, in_float128_range,
  rounded32_generic, rounded64_generic, rounded128_generic,
  fp32_of_real, fp64_of_real, fp128_of_real,
  fp32_of_Z, fp64_of_Z, fp128_of_Z,
  Z_to_fp32, Z_to_fp64, Z_to_fp128,
  fp32_to_R, fp64_to_R, fp128_to_R,
  fp32_to_R_total, fp64_to_R_total, fp128_to_R_total,
  fp32_zero, fp32_neg_zero, fp64_zero, fp64_neg_zero,
  fp128_zero, fp128_neg_zero,
  fp32_pos_infinity, fp32_neg_infinity,
  fp64_pos_infinity, fp64_neg_infinity,
  fp128_pos_infinity, fp128_neg_infinity,
  FLT_MAX, FLT_MIN, DBL_MAX, DBL_MIN, LDBL_MAX, LDBL_MIN
] => 5811131806653759997

section KernelCompatibilityTests

set_option maxRecDepth 100000

theorem fp32_of_bits_neg_one :
    bits_of_fp32 (fp32_of_bits (-1)) = 2147483647 := by decide
theorem fp32_of_bits_width :
    bits_of_fp32 (fp32_of_bits 4294967296) = 2147483648 := by decide
theorem fp32_of_bits_double_width_pred :
    bits_of_fp32 (fp32_of_bits 8589934591) = 4294967295 := by decide
theorem fp64_of_bits_neg_one :
    bits_of_fp64 (fp64_of_bits (-1)) = 9223372036854775807 := by decide
theorem fp64_of_bits_width :
    bits_of_fp64 (fp64_of_bits 18446744073709551616) =
      9223372036854775808 := by decide
theorem fp64_of_bits_double_width_pred :
    bits_of_fp64 (fp64_of_bits 36893488147419103231) =
      18446744073709551615 := by decide
theorem fp128_of_bits_neg_one :
    bits_of_fp128 (fp128_of_bits (-1)) = Z.pow 2 127 - 1 := by decide
theorem fp128_of_bits_width :
    bits_of_fp128 (fp128_of_bits (Z.pow 2 128)) = Z.pow 2 127 := by decide
theorem fp128_of_bits_double_width_pred :
    bits_of_fp128 (fp128_of_bits (Z.pow 2 129 - 1)) = max_unsigned_128 := by
  decide

theorem fexp32_zero : fexp32 0 = -24 := by decide
theorem fexp32_below_emin : fexp32 (-200) = -149 := by decide
theorem fexp64_below_emin : fexp64 (-2000) = -1074 := by decide
theorem fexp128_zero : fexp128 0 = -113 := by decide

#print axioms fp32_of_bits_neg_one
#print axioms fp128_of_bits_double_width_pred
#print axioms fexp128_zero

end KernelCompatibilityTests

example : bits_of_fp32 (fp32_add (fp32_of_bits 0x3f800000)
    (fp32_of_bits 0x40000000)) = 0x40400000 := by decide +kernel
example : bits_of_fp64 (fp64_div (fp64_of_bits 0x3ff0000000000000)
    (fp64_of_bits 0x4000000000000000)) = 0x3fe0000000000000 := by decide +kernel
example : bits_of_fp128 (fp128_mul (fp128_of_bits 0x40000000000000000000000000000000)
    (fp128_of_bits 0x40008000000000000000000000000000)) =
    0x40018000000000000000000000000000 := by decide +kernel

example : fp32_isFinite FLT_MAX := by rfl
example : fp64_isInf fp64_pos_infinity := True.intro
example : fp128_isNaN fp128_nan := by rfl
example : fp32_compare fp32_zero fp32_neg_zero = some .eq := by decide +kernel
example : fp32_compare fp32_nan fp32_zero = none := by decide +kernel

example (z : Int) : fp32_of_Z z = fp32_of_real (z : Real) := rfl
example (z : Int) : fp64_of_Z z = fp64_of_real (z : Real) := rfl
example (z : Int) : fp128_of_Z z = fp128_of_real (z : Real) := rfl

section RealCompatibilityTests

private theorem rounded32_zero : rounded32 mode_NE 0 = 0 := by
  norm_num [rounded32, Flocq.Core.Generic_fmt.round, Flocq.Core.scaled_mantissa,
    Flocq.IEEE754.BinarySingleNaN.round_mode, Flocq.Core.Round_NE.ZnearestE,
    Flocq.Core.Generic_fmt.Znearest, Flocq.Core.Raux.Zfloor, Flocq.Core.Defs.F2R]
example : in_float32_range mode_NE 0 := by
  change |rounded32 mode_NE 0| < Flocq.Core.bpow Flocq.Core.radix2 128
  rw [rounded32_zero, abs_zero]
  exact Flocq.Core.Raux.bpow_gt_0 _ _
example (m : mode) (r : Real) :
    Flocq.Core.generic_format Flocq.Core.radix2 fexp64 (rounded64 m r) :=
  rounded64_generic m r

example : fp32_to_R fp32_pos_infinity = none := by rfl
example : fp64_to_R_total fp64_nan = 0 := by rfl
example (x : fp32) (h : Binary.is_finite 24 128 x = true) :
    fp32_to_R x = some (B2R 24 128 x) := by
  simp only [fp32_to_R, h, ↓reduceIte]
example (x : fp128) (h : Binary.is_finite 113 16384 x = false) :
    fp128_to_R x = none := by
  simp only [fp128_to_R, h, Bool.false_eq_true, ↓reduceIte]
example : fp32_of_real 0 = fp32_zero := by
  unfold fp32_of_real
  rw [rounded32_zero]
  have htrunc : Flocq.Core.Ztrunc (0 : Real) = 0 := by
    simpa only [Int.cast_zero] using Flocq.Core.Raux.Ztrunc_IZR 0
  simp only [Flocq.Core.scaled_mantissa, zero_mul, htrunc,
    Flocq.Core.Raux.Rlt_bool_false 0 0 (le_refl 0)]
  rfl

#print axioms rounded32_generic
#print axioms fp32_of_real
#print axioms fp128_to_R_total

end RealCompatibilityTests

#print axioms fp32_add
#print axioms bits_of_float_value_range
#print axioms bits_of_long_double_value_range


section ConversionContracts

open Flocq.Core

#check fp32_to_fp64_exact
example : ∀ x : fp32, Binary.is_finite 24 128 x = true →
    Binary.is_finite 53 1024 (fp32_to_fp64 x) = true ∧
    Binary.B2R 53 1024 (fp32_to_fp64 x) = Binary.B2R 24 128 x := fp32_to_fp64_exact

example (s : Bool) (m : Coq.Numbers.BinNums.positive) (e : Int)
    (h : Coq.Floats.SpecFloat.bounded 24 128 m e = true) :
    fp32_to_fp64 (.B754_finite s m e h) =
      Binary.binary_normalize 53 1024 ⟨by decide⟩ ⟨by decide⟩ mode_NE
        (Coq.Floats.SpecFloat.cond_Zopp s m.toInt) e s := rfl

#print axioms fp32_to_fp64_exact

#check fp64_to_fp32_round
example : ∀ x : fp64, Binary.is_finite 53 1024 x = true →
    |rounded32 mode_NE (Binary.B2R 53 1024 x)| < bpow radix2 128 →
    Binary.is_finite 24 128 (fp64_to_fp32 x) = true ∧
    Binary.B2R 24 128 (fp64_to_fp32 x) = rounded32 mode_NE (Binary.B2R 53 1024 x) := fp64_to_fp32_round

example (s : Bool) (m : Coq.Numbers.BinNums.positive) (e : Int)
    (h : Coq.Floats.SpecFloat.bounded 53 1024 m e = true) :
    fp64_to_fp32 (.B754_finite s m e h) =
      Binary.binary_normalize 24 128 ⟨by decide⟩ ⟨by decide⟩ mode_NE
        (Coq.Floats.SpecFloat.cond_Zopp s m.toInt) e s := rfl

#print axioms fp64_to_fp32_round

#check fp32_to_fp128_exact
example : ∀ x : fp32, Binary.is_finite 24 128 x = true →
    Binary.is_finite 113 16384 (fp32_to_fp128 x) = true ∧
    Binary.B2R 113 16384 (fp32_to_fp128 x) = Binary.B2R 24 128 x := fp32_to_fp128_exact

example (s : Bool) (m : Coq.Numbers.BinNums.positive) (e : Int)
    (h : Coq.Floats.SpecFloat.bounded 24 128 m e = true) :
    fp32_to_fp128 (.B754_finite s m e h) =
      Binary.binary_normalize 113 16384 ⟨by decide⟩ ⟨by decide⟩ mode_NE
        (Coq.Floats.SpecFloat.cond_Zopp s m.toInt) e s := rfl

#print axioms fp32_to_fp128_exact

#check fp64_to_fp128_exact
example : ∀ x : fp64, Binary.is_finite 53 1024 x = true →
    Binary.is_finite 113 16384 (fp64_to_fp128 x) = true ∧
    Binary.B2R 113 16384 (fp64_to_fp128 x) = Binary.B2R 53 1024 x := fp64_to_fp128_exact

example (s : Bool) (m : Coq.Numbers.BinNums.positive) (e : Int)
    (h : Coq.Floats.SpecFloat.bounded 53 1024 m e = true) :
    fp64_to_fp128 (.B754_finite s m e h) =
      Binary.binary_normalize 113 16384 ⟨by decide⟩ ⟨by decide⟩ mode_NE
        (Coq.Floats.SpecFloat.cond_Zopp s m.toInt) e s := rfl

#print axioms fp64_to_fp128_exact

#check fp128_to_fp32_round
example : ∀ x : fp128, Binary.is_finite 113 16384 x = true →
    |rounded32 mode_NE (Binary.B2R 113 16384 x)| < bpow radix2 128 →
    Binary.is_finite 24 128 (fp128_to_fp32 x) = true ∧
    Binary.B2R 24 128 (fp128_to_fp32 x) = rounded32 mode_NE (Binary.B2R 113 16384 x) := fp128_to_fp32_round

example (s : Bool) (m : Coq.Numbers.BinNums.positive) (e : Int)
    (h : Coq.Floats.SpecFloat.bounded 113 16384 m e = true) :
    fp128_to_fp32 (.B754_finite s m e h) =
      Binary.binary_normalize 24 128 ⟨by decide⟩ ⟨by decide⟩ mode_NE
        (if s then -m.toInt else m.toInt) e s := rfl

#print axioms fp128_to_fp32_round

#check fp128_to_fp64_round
example : ∀ x : fp128, Binary.is_finite 113 16384 x = true →
    |rounded64 mode_NE (Binary.B2R 113 16384 x)| < bpow radix2 1024 →
    Binary.is_finite 53 1024 (fp128_to_fp64 x) = true ∧
    Binary.B2R 53 1024 (fp128_to_fp64 x) = rounded64 mode_NE (Binary.B2R 113 16384 x) := fp128_to_fp64_round

example (s : Bool) (m : Coq.Numbers.BinNums.positive) (e : Int)
    (h : Coq.Floats.SpecFloat.bounded 113 16384 m e = true) :
    fp128_to_fp64 (.B754_finite s m e h) =
      Binary.binary_normalize 53 1024 ⟨by decide⟩ ⟨by decide⟩ mode_NE
        (if s then -m.toInt else m.toInt) e s := rfl

#print axioms fp128_to_fp64_round

#check_floatlib_api_contract [
  fp32_to_fp64_exact, fp64_to_fp32_round, fp32_to_fp128_exact,
  fp64_to_fp128_exact, fp128_to_fp32_round, fp128_to_fp64_round
] => 5158366893102102533

-- The new theorem can be composed at both zero signs without a finite constructor.
example (s : Bool) :
    Binary.B2R 113 16384 (fp32_to_fp128 (.B754_zero s)) = 0 :=
  (fp32_to_fp128_exact (.B754_zero s) rfl).2

example (s : Bool) :
    Binary.B2R 24 128 (fp128_to_fp32 (.B754_zero s)) =
      rounded32 mode_NE 0 := by
  have hz : rounded32 mode_NE 0 = 0 := by
    norm_num [rounded32, Generic_fmt.round, scaled_mantissa,
      BinarySingleNaN.round_mode, Round_NE.ZnearestE, Generic_fmt.Znearest,
      Raux.Zfloor, Defs.F2R]
  exact (fp128_to_fp32_round (.B754_zero s) rfl
    (by change |rounded32 mode_NE 0| < bpow radix2 128
        rw [hz, abs_zero]
        exact Raux.bpow_gt_0 _ _)).2

-- No theorem may remove the overflow guard merely because the source is finite.
example (x : fp128) (hf : Binary.is_finite 113 16384 x = true)
    (hr : |rounded64 mode_NE (Binary.B2R 113 16384 x)| < bpow radix2 1024) :
    Binary.is_finite 53 1024 (fp128_to_fp64 x) = true ∧
      Binary.B2R 53 1024 (fp128_to_fp64 x) = rounded64 mode_NE (Binary.B2R 113 16384 x) := by
  fail_if_success exact fp128_to_fp64_round x hf
  exact fp128_to_fp64_round x hf hr

end ConversionContracts

end FloatLibTests
