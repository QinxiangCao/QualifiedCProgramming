import SimpleC.SL.FloatLib
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-!
Source: annotated_simplec/test/float_conversion_test.v at
ee99a2f92cc4af509a8090cc48189c6620bf997d (unchanged from 6a6bb23).

`Source` contains exactly the 28 active source Examples, in source order and
with identical names and statements. `BoundaryRegression` is additional Lean
coverage, not a claim that the source has more than 28 tests.
-/

namespace FloatLibSourceTests

open SimpleC.SL.FloatLib
open Flocq.IEEE754

set_option maxRecDepth 100000

-- Once the mantissa and guard bit vanish, further right shifts preserve sticky.
-- Use a checked fixed-point proof instead of reducing 16,000 nested calls.
private theorem iter_shr_sticky (p : Coq.Numbers.BinNums.positive) :
    Coq.Floats.SpecFloat.iter_pos Coq.Floats.SpecFloat.shr_1 p ⟨0, false, true⟩ =
      ⟨0, false, true⟩ := by
  induction p with
  | xH => rfl
  | xO p ih => simp only [Coq.Floats.SpecFloat.iter_pos, ih]
  | xI p ih =>
      change Coq.Floats.SpecFloat.iter_pos Coq.Floats.SpecFloat.shr_1 p
        (Coq.Floats.SpecFloat.iter_pos Coq.Floats.SpecFloat.shr_1 p ⟨0, false, true⟩) = _
      rw [ih, ih]

private theorem iter_shr_guard (p : Coq.Numbers.BinNums.positive) :
    Coq.Floats.SpecFloat.iter_pos Coq.Floats.SpecFloat.shr_1 p ⟨0, true, false⟩ =
      ⟨0, false, true⟩ := by
  induction p with
  | xH => rfl
  | xO p ih => rw [Coq.Floats.SpecFloat.iter_pos, ih, iter_shr_sticky]
  | xI p ih =>
      change Coq.Floats.SpecFloat.iter_pos Coq.Floats.SpecFloat.shr_1 p
        (Coq.Floats.SpecFloat.iter_pos Coq.Floats.SpecFloat.shr_1 p ⟨0, false, true⟩) = _
      rw [iter_shr_sticky, iter_shr_sticky]

private theorem iter_shr_one (p : Coq.Numbers.BinNums.positive) :
    Coq.Floats.SpecFloat.iter_pos Coq.Floats.SpecFloat.shr_1 p ⟨1, false, false⟩ =
      if p = .xH then ⟨0, true, false⟩ else ⟨0, false, true⟩ := by
  induction p with
  | xH => rfl
  | xO p ih =>
      rw [Coq.Floats.SpecFloat.iter_pos, ih]
      by_cases hp : p = .xH
      · subst p; rfl
      · rw [if_neg hp, iter_shr_sticky]; rfl
  | xI p ih =>
      change Coq.Floats.SpecFloat.iter_pos Coq.Floats.SpecFloat.shr_1 p
        (Coq.Floats.SpecFloat.iter_pos Coq.Floats.SpecFloat.shr_1 p ⟨0, true, false⟩) = _
      rw [iter_shr_guard, iter_shr_sticky]; rfl

private theorem shr_fexp_one (p e ex n : Int) (hn : 1 < n)
    (h : Coq.Floats.SpecFloat.fexp p e
      (Coq.Floats.SpecFloat.Zdigits2 1 + ex) - ex = n) :
    Coq.Floats.SpecFloat.shr_fexp p e 1 ex .loc_Exact =
      (⟨0, false, true⟩, ex + n) := by
  have hp : Coq.Numbers.BinNums.positive.ofInt n ≠ .xH := by
    intro heq
    have hc := Coq.Numbers.BinNums.positive.toInt_ofInt n (by omega)
    rw [heq] at hc
    change 1 = n at hc
    omega
  unfold Coq.Floats.SpecFloat.shr_fexp Coq.Floats.SpecFloat.shr
  rw [h, if_pos (by omega)]
  change (Coq.Floats.SpecFloat.iter_pos Coq.Floats.SpecFloat.shr_1
    (Coq.Numbers.BinNums.positive.ofInt n) ⟨1, false, false⟩, _) = _
  rw [iter_shr_one, if_neg hp]

private theorem round_one_underflow (p e ex emin : Int)
    (ha : BinarySingleNaN.shl_align_fexp p e 1 ex = (1, ex))
    (hs : Coq.Floats.SpecFloat.shr_fexp p e 1 ex .loc_Exact =
      (⟨0, false, true⟩, emin))
    (hz : Coq.Floats.SpecFloat.shr_fexp p e 0 emin .loc_Exact =
      (⟨0, false, false⟩, emin)) :
    BinarySingleNaN.binary_round p e mode_NE false 1 ex =
      Coq.Floats.SpecFloat.S754_zero false := by
  unfold BinarySingleNaN.binary_round
  rw [ha]
  change BinarySingleNaN.binary_round_aux p e mode_NE false 1 ex .loc_Exact = _
  unfold BinarySingleNaN.binary_round_aux
  rw [hs]
  change (let (mrs, _) := Coq.Floats.SpecFloat.shr_fexp p e 0 emin .loc_Exact
          if mrs.shr_m = 0 then Coq.Floats.SpecFloat.S754_zero false else _) = _
  rw [hz]
  rfl

private theorem round_tiny32 :
    BinarySingleNaN.binary_round 24 128 mode_NE false 1 (-16494) =
      Coq.Floats.SpecFloat.S754_zero false :=
  round_one_underflow 24 128 (-16494) (-149) (by decide +kernel)
    (shr_fexp_one 24 128 (-16494) 16345 (by decide) (by decide)) (by decide +kernel)

private theorem round_tiny64 :
    BinarySingleNaN.binary_round 53 1024 mode_NE false 1 (-16494) =
      Coq.Floats.SpecFloat.S754_zero false :=
  round_one_underflow 53 1024 (-16494) (-1074) (by decide +kernel)
    (shr_fexp_one 53 1024 (-16494) 15420 (by decide) (by decide)) (by decide +kernel)

private theorem normalize_one_zero (p e ex : Int) (hp : Flocq.Core.Prec_gt_0 p)
    (he : Prec_lt_emax p e)
    (h : BinarySingleNaN.binary_round p e mode_NE false 1 ex =
      Coq.Floats.SpecFloat.S754_zero false) :
    Binary.binary_normalize p e hp he mode_NE 1 ex false = Binary.B754_zero false := by
  apply Binary.B2FF_inj p e
  rw [Binary.binary_normalize, Binary.B2FF_BSN2B']
  change Binary.SF2FF (BinarySingleNaN.B2SF (BinarySingleNaN.SF2B _ _)) = _
  rw [BinarySingleNaN.B2SF_SF2B]
  change Binary.SF2FF (BinarySingleNaN.binary_round p e mode_NE false 1 ex) = _
  rw [h]
  rfl

namespace Source

theorem widen_one :
    bits_of_fp64 (fp32_to_fp64 (fp32_of_bits 1065353216)) =
      4607182418800017408 := by decide +kernel

theorem narrow_one :
    bits_of_fp32 (fp64_to_fp32 (fp64_of_bits 4607182418800017408)) =
      1065353216 := by decide +kernel

theorem narrowing_rounds_to_even :
    bits_of_fp32 (fp64_to_fp32 (fp64_of_bits 4715268810125344768)) =
      1266679808 := by decide +kernel

theorem lossy_roundtrip :
    bits_of_fp64 (fp32_to_fp64
      (fp64_to_fp32 (fp64_of_bits 4715268810125344768))) =
      4715268809856909312 := by decide +kernel

theorem widening_preserves_source_value :
    bits_of_fp64 (fp32_to_fp64 (fp32_of_bits 1036831949)) =
      4591870180174331904 := by decide +kernel

theorem widen_negative_zero :
    bits_of_fp64 (fp32_to_fp64 fp32_neg_zero) = 9223372036854775808 := by decide +kernel

theorem narrow_negative_zero :
    bits_of_fp32 (fp64_to_fp32 fp64_neg_zero) = 2147483648 := by decide +kernel

theorem widen_infinity :
    fp32_to_fp64 fp32_neg_infinity = fp64_neg_infinity := rfl

theorem narrow_infinity :
    fp64_to_fp32 fp64_pos_infinity = fp32_pos_infinity := rfl

theorem narrow_overflow :
    fp64_to_fp32 DBL_MAX = fp32_pos_infinity := by decide +kernel

theorem widen_nan :
    Binary.is_nan 53 1024 (fp32_to_fp64 fp32_nan) = true := rfl

theorem narrow_nan :
    Binary.is_nan 24 128 (fp64_to_fp32 fp64_nan) = true := rfl

theorem fp32_to_fp128_negative_zero :
    fp32_to_fp128 fp32_neg_zero = fp128_neg_zero := by decide +kernel

theorem fp32_to_fp128_infinity :
    fp32_to_fp128 fp32_pos_infinity = fp128_pos_infinity := rfl

theorem fp32_to_fp128_nan :
    Binary.is_nan 113 16384 (fp32_to_fp128 fp32_nan) = true := rfl

theorem fp64_to_fp128_negative_zero :
    fp64_to_fp128 fp64_neg_zero = fp128_neg_zero := by decide +kernel

theorem fp64_to_fp128_infinity :
    fp64_to_fp128 fp64_pos_infinity = fp128_pos_infinity := rfl

theorem fp64_to_fp128_nan :
    Binary.is_nan 113 16384 (fp64_to_fp128 fp64_nan) = true := rfl

theorem fp128_to_fp32_negative_zero :
    fp128_to_fp32 fp128_neg_zero = fp32_neg_zero := by decide +kernel

theorem fp128_to_fp32_infinity :
    fp128_to_fp32 fp128_pos_infinity = fp32_pos_infinity := rfl

theorem fp128_to_fp32_nan :
    Binary.is_nan 24 128 (fp128_to_fp32 fp128_nan) = true := rfl

theorem fp128_to_fp64_negative_zero :
    fp128_to_fp64 fp128_neg_zero = fp64_neg_zero := by decide +kernel

theorem fp128_to_fp64_infinity :
    fp128_to_fp64 fp128_pos_infinity = fp64_pos_infinity := rfl

theorem fp128_to_fp64_nan :
    Binary.is_nan 53 1024 (fp128_to_fp64 fp128_nan) = true := rfl

theorem fp128_to_fp32_overflow :
    fp128_to_fp32 LDBL_MAX = fp32_pos_infinity := by decide +kernel

theorem fp128_to_fp64_overflow :
    fp128_to_fp64 LDBL_MAX = fp64_pos_infinity := by decide +kernel

theorem fp128_subnormal_underflows_to_fp32 :
    bits_of_fp32 (fp128_to_fp32 (fp128_of_bits 1)) = 0 := by
  change bits_of_fp32 (Binary.binary_normalize 24 128 _ _ mode_NE 1 (-16494) false) = 0
  rw [normalize_one_zero 24 128 _ _ _ round_tiny32]
  rfl

theorem fp128_subnormal_underflows_to_fp64 :
    bits_of_fp64 (fp128_to_fp64 (fp128_of_bits 1)) = 0 := by
  change bits_of_fp64 (Binary.binary_normalize 53 1024 _ _ mode_NE 1 (-16494) false) = 0
  rw [normalize_one_zero 53 1024 _ _ _ round_tiny64]
  rfl

end Source

-- The two proofs above avoid deep kernel recursion. Also execute the unchanged
-- source algorithm directly; this check does not contribute an axiom or proof.
#eval show IO Unit from do
  let tiny := fp128_of_bits 1
  unless bits_of_fp32 (fp128_to_fp32 tiny) == 0 do
    throw (IO.userError "binary128 minimum subnormal did not underflow to binary32 zero")
  unless bits_of_fp64 (fp128_to_fp64 tiny) == 0 do
    throw (IO.userError "binary128 minimum subnormal did not underflow to binary64 zero")

namespace BoundaryRegression

theorem positive_zero_all_conversions :
    (fp32_to_fp64 fp32_zero = fp64_zero) ∧
    (fp64_to_fp32 fp64_zero = fp32_zero) ∧
    (fp32_to_fp128 fp32_zero = fp128_zero) ∧
    (fp64_to_fp128 fp64_zero = fp128_zero) ∧
    (fp128_to_fp32 fp128_zero = fp32_zero) ∧
    (fp128_to_fp64 fp128_zero = fp64_zero) := by decide +kernel

theorem both_infinities_all_conversions :
    (fp32_to_fp64 fp32_pos_infinity = fp64_pos_infinity) ∧
    (fp64_to_fp32 fp64_neg_infinity = fp32_neg_infinity) ∧
    (fp32_to_fp128 fp32_neg_infinity = fp128_neg_infinity) ∧
    (fp64_to_fp128 fp64_neg_infinity = fp128_neg_infinity) ∧
    (fp128_to_fp32 fp128_neg_infinity = fp32_neg_infinity) ∧
    (fp128_to_fp64 fp128_neg_infinity = fp64_neg_infinity) := by decide +kernel

-- Noncanonical signed NaNs must be replaced, not merely remain classified NaN.
theorem canonical_nan_all_conversions :
    (fp32_to_fp64 (fp32_of_bits 0xffc12345) = fp64_nan) ∧
    (fp64_to_fp32 (fp64_of_bits 0xfff123456789abcd) = fp32_nan) ∧
    (fp32_to_fp128 (fp32_of_bits 0xffc12345) = fp128_nan) ∧
    (fp64_to_fp128 (fp64_of_bits 0xfff123456789abcd) = fp128_nan) ∧
    (fp128_to_fp32 (fp128_of_bits 0xffff123456789abcdef0123456789abc) = fp32_nan) ∧
    (fp128_to_fp64 (fp128_of_bits 0xffff123456789abcdef0123456789abc) = fp64_nan) :=
  by decide +kernel

theorem nan_payload_roundtrip32 :
    ([0x7f800001, 0x7fc12345, 0xff800001, 0xffffffff] : List Int).map
      (fun z => bits_of_fp32 (fp32_of_bits z)) =
      [0x7f800001, 0x7fc12345, 0xff800001, 0xffffffff] := by decide +kernel

theorem nan_payload_roundtrip64 :
    ([0x7ff0000000000001, 0x7ff8123456789abc,
       0xfff0000000000001, 0xffffffffffffffff] : List Int).map
      (fun z => bits_of_fp64 (fp64_of_bits z)) =
      [0x7ff0000000000001, 0x7ff8123456789abc,
       0xfff0000000000001, 0xffffffffffffffff] := by decide +kernel

theorem nan_payload_roundtrip128 :
    ([0x7fff0000000000000000000000000001, 0x7fff8000000000000000000000000042,
       0xffff0000000000000000000000000001, 0xffffffffffffffffffffffffffffffff] : List Int).map
      (fun z => bits_of_fp128 (fp128_of_bits z)) =
      [0x7fff0000000000000000000000000001, 0x7fff8000000000000000000000000042,
       0xffff0000000000000000000000000001, 0xffffffffffffffffffffffffffffffff] :=
  by decide +kernel

theorem widening_smallest_subnormal :
    (bits_of_fp64 (fp32_to_fp64 (fp32_of_bits 1)) = 874 * 2 ^ 52) ∧
    (bits_of_fp128 (fp32_to_fp128 (fp32_of_bits 1)) = 16234 * 2 ^ 112) ∧
    (bits_of_fp128 (fp64_to_fp128 (fp64_of_bits 1)) = 15309 * 2 ^ 112) :=
  by decide +kernel

theorem finite_one_fp128_conversions :
    (bits_of_fp128 (fp32_to_fp128 (fp32_of_bits 0x3f800000)) = 16383 * 2 ^ 112) ∧
    (bits_of_fp128 (fp64_to_fp128 (fp64_of_bits 0x3ff0000000000000)) = 16383 * 2 ^ 112) ∧
    (bits_of_fp32 (fp128_to_fp32 (fp128_of_bits (16383 * 2 ^ 112))) = 0x3f800000) ∧
    (bits_of_fp64 (fp128_to_fp64 (fp128_of_bits (16383 * 2 ^ 112))) = 0x3ff0000000000000) :=
  by decide +kernel

theorem negative_finite_all_conversions :
    (bits_of_fp64 (fp32_to_fp64 (fp32_of_bits 0xbf800000)) = 0xbff0000000000000) ∧
    (bits_of_fp32 (fp64_to_fp32 (fp64_of_bits 0xbff0000000000000)) = 0xbf800000) ∧
    (bits_of_fp128 (fp32_to_fp128 (fp32_of_bits 0xbf800000)) = 2 ^ 127 + 16383 * 2 ^ 112) ∧
    (bits_of_fp128 (fp64_to_fp128 (fp64_of_bits 0xbff0000000000000)) = 2 ^ 127 + 16383 * 2 ^ 112) ∧
    (bits_of_fp32 (fp128_to_fp32 (fp128_of_bits (2 ^ 127 + 16383 * 2 ^ 112))) = 0xbf800000) ∧
    (bits_of_fp64 (fp128_to_fp64 (fp128_of_bits (2 ^ 127 + 16383 * 2 ^ 112))) = 0xbff0000000000000) :=
  by decide +kernel

theorem exact_subnormal_narrowing :
    (bits_of_fp32 (fp64_to_fp32 (fp64_of_bits (874 * 2 ^ 52))) = 1) ∧
    (bits_of_fp32 (fp128_to_fp32 (fp128_of_bits (16234 * 2 ^ 112))) = 1) ∧
    (bits_of_fp64 (fp128_to_fp64 (fp128_of_bits (15309 * 2 ^ 112))) = 1) :=
  by decide +kernel

theorem fp64_to_fp32_subnormal_halfway :
    (bits_of_fp32 (fp64_to_fp32 (fp64_of_bits (873 * 2 ^ 52))) = 0) ∧
    (bits_of_fp32 (fp64_to_fp32 (fp64_of_bits (873 * 2 ^ 52 + 1))) = 1) ∧
    (bits_of_fp32 (fp64_to_fp32 (fp64_of_bits (2 ^ 63 + 873 * 2 ^ 52))) = 2 ^ 31) :=
  by decide +kernel

theorem fp128_to_fp32_subnormal_halfway :
    (bits_of_fp32 (fp128_to_fp32 (fp128_of_bits (16233 * 2 ^ 112))) = 0) ∧
    (bits_of_fp32 (fp128_to_fp32 (fp128_of_bits (16233 * 2 ^ 112 + 1))) = 1) ∧
    (bits_of_fp32 (fp128_to_fp32 (fp128_of_bits (2 ^ 127 + 16233 * 2 ^ 112))) = 2 ^ 31) ∧
    (bits_of_fp32 (fp128_to_fp32 (fp128_of_bits (16234 * 2 ^ 112 + 2 ^ 111))) = 2) :=
  by decide +kernel

theorem fp128_to_fp64_subnormal_halfway :
    (bits_of_fp64 (fp128_to_fp64 (fp128_of_bits (15308 * 2 ^ 112))) = 0) ∧
    (bits_of_fp64 (fp128_to_fp64 (fp128_of_bits (15308 * 2 ^ 112 + 1))) = 1) ∧
    (bits_of_fp64 (fp128_to_fp64 (fp128_of_bits (2 ^ 127 + 15308 * 2 ^ 112))) = 2 ^ 63) ∧
    (bits_of_fp64 (fp128_to_fp64 (fp128_of_bits (15309 * 2 ^ 112 + 2 ^ 111))) = 2) :=
  by decide +kernel

theorem fp128_to_fp32_normal_halfway :
    (bits_of_fp32 (fp128_to_fp32 (fp128_of_bits (16383 * 2 ^ 112 + 2 ^ 88 - 1))) = 0x3f800000) ∧
    (bits_of_fp32 (fp128_to_fp32 (fp128_of_bits (16383 * 2 ^ 112 + 2 ^ 88))) = 0x3f800000) ∧
    (bits_of_fp32 (fp128_to_fp32 (fp128_of_bits (16383 * 2 ^ 112 + 2 ^ 88 + 1))) = 0x3f800001) ∧
    (bits_of_fp32 (fp128_to_fp32 (fp128_of_bits (16383 * 2 ^ 112 + 3 * 2 ^ 88))) = 0x3f800002) :=
  by decide +kernel

theorem fp128_to_fp64_normal_halfway :
    (bits_of_fp64 (fp128_to_fp64 (fp128_of_bits (16383 * 2 ^ 112 + 2 ^ 59 - 1))) = 0x3ff0000000000000) ∧
    (bits_of_fp64 (fp128_to_fp64 (fp128_of_bits (16383 * 2 ^ 112 + 2 ^ 59))) = 0x3ff0000000000000) ∧
    (bits_of_fp64 (fp128_to_fp64 (fp128_of_bits (16383 * 2 ^ 112 + 2 ^ 59 + 1))) = 0x3ff0000000000001) ∧
    (bits_of_fp64 (fp128_to_fp64 (fp128_of_bits (16383 * 2 ^ 112 + 3 * 2 ^ 59))) = 0x3ff0000000000002) :=
  by decide +kernel

-- The source's LDBL_MAX bit pattern denotes infinity, so test true finite maxima too.
theorem fp128_maximum_finite_overflow :
    (fp128_to_fp32 (fp128_of_bits (2 ^ 127 - 2 ^ 112 - 1)) = fp32_pos_infinity) ∧
    (fp128_to_fp64 (fp128_of_bits (2 ^ 127 - 2 ^ 112 - 1)) = fp64_pos_infinity) ∧
    (fp128_to_fp32 (fp128_of_bits (2 ^ 128 - 2 ^ 112 - 1)) = fp32_neg_infinity) ∧
    (fp128_to_fp64 (fp128_of_bits (2 ^ 128 - 2 ^ 112 - 1)) = fp64_neg_infinity) :=
  by decide +kernel

private def modes : List mode := [mode_NE, mode_ZR, mode_DN, mode_UP, mode_NA]

theorem addition_all_modes :
    modes.map (fun md => bits_of_fp32 (Bplus 24 128 ⟨by decide⟩ ⟨by decide⟩ fp32_binary_nan md
      (fp32_of_bits 0x3f800000) (fp32_of_bits 0x33800000))) =
      [0x3f800000, 0x3f800000, 0x3f800000, 0x3f800001, 0x3f800001] := by decide +kernel

theorem negative_addition_all_modes :
    modes.map (fun md => bits_of_fp32 (Bplus 24 128 ⟨by decide⟩ ⟨by decide⟩ fp32_binary_nan md
      (fp32_of_bits 0xbf800000) (fp32_of_bits 0xb3800000))) =
      [0xbf800000, 0xbf800000, 0xbf800001, 0xbf800000, 0xbf800001] := by decide +kernel

theorem subtraction_all_modes :
    modes.map (fun md => bits_of_fp32 (Bminus 24 128 ⟨by decide⟩ ⟨by decide⟩ fp32_binary_nan md
      (fp32_of_bits 0x3f800000) (fp32_of_bits 0xb3800000))) =
      [0x3f800000, 0x3f800000, 0x3f800000, 0x3f800001, 0x3f800001] := by decide +kernel

theorem multiplication_all_modes :
    modes.map (fun md => bits_of_fp32 (Bmult 24 128 ⟨by decide⟩ ⟨by decide⟩ fp32_binary_nan md
      (fp32_of_bits 0x3f800001) (fp32_of_bits 0x3f800001))) =
      [0x3f800002, 0x3f800002, 0x3f800002, 0x3f800003, 0x3f800002] := by decide +kernel

theorem division_all_modes :
    modes.map (fun md => bits_of_fp32 (Bdiv 24 128 ⟨by decide⟩ ⟨by decide⟩ fp32_binary_nan md
      (fp32_of_bits 0x3f800000) (fp32_of_bits 0x40400000))) =
      [0x3eaaaaab, 0x3eaaaaaa, 0x3eaaaaaa, 0x3eaaaaab, 0x3eaaaaab] := by decide +kernel

theorem exact_cancellation_all_modes :
    modes.map (fun md => bits_of_fp32 (Bplus 24 128 ⟨by decide⟩ ⟨by decide⟩ fp32_binary_nan md
      (fp32_of_bits 0x3f800000) (fp32_of_bits 0xbf800000))) =
      [0, 0, 0x80000000, 0, 0] := by decide +kernel

theorem overflow_all_modes :
    modes.map (fun md => bits_of_fp32 (Bmult 24 128 ⟨by decide⟩ ⟨by decide⟩ fp32_binary_nan md
      FLT_MAX (fp32_of_bits 0x40000000))) =
      [0x7f800000, 0x7f7fffff, 0x7f7fffff, 0x7f800000, 0x7f800000] := by decide +kernel

theorem negative_overflow_all_modes :
    modes.map (fun md => bits_of_fp32 (Bmult 24 128 ⟨by decide⟩ ⟨by decide⟩ fp32_binary_nan md
      (fp32_of_bits 0xff7fffff) (fp32_of_bits 0x40000000))) =
      [0xff800000, 0xff7fffff, 0xff800000, 0xff7fffff, 0xff800000] := by decide +kernel

theorem subnormal_halfway_all_modes :
    modes.map (fun md => bits_of_fp32 (Bdiv 24 128 ⟨by decide⟩ ⟨by decide⟩ fp32_binary_nan md
      (fp32_of_bits 1) (fp32_of_bits 0x40000000))) = [0, 0, 0, 1, 1] := by decide +kernel

private def one128Bits : Int := 16383 * 2 ^ 112
private def third128LowerBits : Int := 16380 * 2 ^ 112 + 2 ^ 114 / 3

theorem fp128_addition_all_modes :
    modes.map (fun md => bits_of_fp128 (Bplus 113 16384 ⟨by decide⟩ ⟨by decide⟩ fp128_binary_nan md
      (fp128_of_bits one128Bits) (fp128_of_bits (16270 * 2 ^ 112)))) =
      [one128Bits, one128Bits, one128Bits, one128Bits + 1, one128Bits + 1] := by decide +kernel

theorem fp128_subtraction_all_modes :
    modes.map (fun md => bits_of_fp128 (Bminus 113 16384 ⟨by decide⟩ ⟨by decide⟩ fp128_binary_nan md
      (fp128_of_bits one128Bits) (fp128_of_bits (2 ^ 127 + 16270 * 2 ^ 112)))) =
      [one128Bits, one128Bits, one128Bits, one128Bits + 1, one128Bits + 1] := by decide +kernel

theorem fp128_multiplication_all_modes :
    modes.map (fun md => bits_of_fp128 (Bmult 113 16384 ⟨by decide⟩ ⟨by decide⟩ fp128_binary_nan md
      (fp128_of_bits (one128Bits + 1)) (fp128_of_bits (one128Bits + 1)))) =
      [one128Bits + 2, one128Bits + 2, one128Bits + 2, one128Bits + 3, one128Bits + 2] :=
  by decide +kernel

theorem fp128_division_all_modes :
    modes.map (fun md => bits_of_fp128 (Bdiv 113 16384 ⟨by decide⟩ ⟨by decide⟩ fp128_binary_nan md
      (fp128_of_bits one128Bits) (fp128_of_bits (16384 * 2 ^ 112 + 2 ^ 111)))) =
      [third128LowerBits, third128LowerBits, third128LowerBits,
       third128LowerBits + 1, third128LowerBits] := by decide +kernel

end BoundaryRegression

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let sourceNames := env.constants.toList.filterMap fun (name, info) =>
    if name.getPrefix == `FloatLibSourceTests.Source && info matches .thmInfo _ then some name else none
  unless sourceNames.length = 28 do
    throwError "expected exactly 28 source tests, found {sourceNames.length}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in env.constants.toList do
    if (`FloatLibSourceTests).isPrefixOf name && info matches .thmInfo _ then
      for axiomName in ← collectAxioms name do
        unless allowed.contains axiomName do
          throwError "test {name} depends on disallowed axiom {axiomName}"
  logInfo m!"All 28 source tests and FloatLib boundary regressions are kernel-checked"

end FloatLibSourceTests
