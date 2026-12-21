import Flocq.Core.Core
import AUXLib.Defaults
import Flocq.IEEE754.Binary
import Flocq.IEEE754.Bits
import Flocq.Compatibility.IEEEReal
import compcert.lib.Integers
import Lean.Elab.Tactic.Omega

namespace SimpleC.SL.FloatLib

open CompCert
open Flocq.IEEE754
open Coq.Numbers.BinNums
open Flocq.Core

-- Constructor-based default, matching the public Rocq FloatLib instance.
-- No precision assumptions are required to represent positive zero.
instance binary_float_inhabited (prec emax : Int) :
    Inhabited (binary_float prec emax) := ⟨Binary.B754_zero false⟩

private instance fp32_prec_gt_0 : Prec_gt_0 24 := ⟨by decide⟩
private instance fp32_prec_lt_emax : Prec_lt_emax 24 128 := ⟨by decide⟩
private instance fp64_prec_gt_0 : Prec_gt_0 53 := ⟨by decide⟩
private instance fp64_prec_lt_emax : Prec_lt_emax 53 1024 := ⟨by decide⟩
private instance fp128_prec_gt_0 : Prec_gt_0 113 := ⟨by decide⟩
private instance fp128_prec_lt_emax : Prec_lt_emax 113 16384 := ⟨by decide⟩

-- Typeclass search must see through the complete source alias chain.
@[reducible] def fp32 : Type := binary32
@[reducible] def fp64 : Type := binary64
@[reducible] def fp128 : Type := binary_float 113 16384

def fp32_nan_payload : positive := .xH
theorem fp32_nan_payload_valid :
    nan_pl 24 fp32_nan_payload = true := by decide

def fp64_nan_payload : positive := .xH
theorem fp64_nan_payload_valid :
    nan_pl 53 fp64_nan_payload = true := by decide

def fp128_nan_payload : positive := .xH
theorem fp128_nan_payload_valid :
    nan_pl 113 fp128_nan_payload = true := by decide

def fp32_nan : fp32 := Binary.B754_nan false fp32_nan_payload fp32_nan_payload_valid
def fp64_nan : fp64 := Binary.B754_nan false fp64_nan_payload fp64_nan_payload_valid
def fp128_nan : fp128 := Binary.B754_nan false fp128_nan_payload fp128_nan_payload_valid

def fp32_unary_nan (_ : fp32) : {x : fp32 // is_nan 24 128 x = true} :=
  ⟨fp32_nan, by decide⟩

def fp64_unary_nan (_ : fp64) : {x : fp64 // is_nan 53 1024 x = true} :=
  ⟨fp64_nan, by decide⟩

def fp128_unary_nan (_ : fp128) : {x : fp128 // is_nan 113 16384 x = true} :=
  ⟨fp128_nan, by decide⟩

def fp32_binary_nan (_ _ : fp32) : {x : fp32 // is_nan 24 128 x = true} :=
  ⟨fp32_nan, by decide⟩

def fp64_binary_nan (_ _ : fp64) : {x : fp64 // is_nan 53 1024 x = true} :=
  ⟨fp64_nan, by decide⟩

def fp128_binary_nan (_ _ : fp128) : {x : fp128 // is_nan 113 16384 x = true} :=
  ⟨fp128_nan, by decide⟩

def fp32_add : fp32 -> fp32 -> fp32 :=
  Bplus 24 128 inferInstance inferInstance fp32_binary_nan mode_NE
def fp32_sub : fp32 -> fp32 -> fp32 :=
  Bminus 24 128 inferInstance inferInstance fp32_binary_nan mode_NE
def fp32_mul : fp32 -> fp32 -> fp32 :=
  Bmult 24 128 inferInstance inferInstance fp32_binary_nan mode_NE
def fp32_div : fp32 -> fp32 -> fp32 :=
  Bdiv 24 128 inferInstance inferInstance fp32_binary_nan mode_NE
def fp32_neg : fp32 -> fp32 := Bopp 24 128 fp32_unary_nan

def fp64_add : fp64 -> fp64 -> fp64 :=
  Bplus 53 1024 inferInstance inferInstance fp64_binary_nan mode_NE
def fp64_sub : fp64 -> fp64 -> fp64 :=
  Bminus 53 1024 inferInstance inferInstance fp64_binary_nan mode_NE
def fp64_mul : fp64 -> fp64 -> fp64 :=
  Bmult 53 1024 inferInstance inferInstance fp64_binary_nan mode_NE
def fp64_div : fp64 -> fp64 -> fp64 :=
  Bdiv 53 1024 inferInstance inferInstance fp64_binary_nan mode_NE
def fp64_neg : fp64 -> fp64 := Bopp 53 1024 fp64_unary_nan

def fp128_add : fp128 -> fp128 -> fp128 :=
  Bplus 113 16384 inferInstance inferInstance fp128_binary_nan mode_NE
def fp128_sub : fp128 -> fp128 -> fp128 :=
  Bminus 113 16384 inferInstance inferInstance fp128_binary_nan mode_NE
def fp128_mul : fp128 -> fp128 -> fp128 :=
  Bmult 113 16384 inferInstance inferInstance fp128_binary_nan mode_NE
def fp128_div : fp128 -> fp128 -> fp128 :=
  Bdiv 113 16384 inferInstance inferInstance fp128_binary_nan mode_NE
def fp128_neg : fp128 -> fp128 := Bopp 113 16384 fp128_unary_nan

-- Annotation arithmetic uses the same IEEE operations as explicit fp*_ calls.
-- In particular, subtraction is rounded floating-point subtraction, not Real subtraction.
instance : Add fp32 := ⟨fp32_add⟩
instance : Sub fp32 := ⟨fp32_sub⟩
instance : Mul fp32 := ⟨fp32_mul⟩
instance : Div fp32 := ⟨fp32_div⟩
instance : Neg fp32 := ⟨fp32_neg⟩
instance : Add fp64 := ⟨fp64_add⟩
instance : Sub fp64 := ⟨fp64_sub⟩
instance : Mul fp64 := ⟨fp64_mul⟩
instance : Div fp64 := ⟨fp64_div⟩
instance : Neg fp64 := ⟨fp64_neg⟩
instance : Add fp128 := ⟨fp128_add⟩
instance : Sub fp128 := ⟨fp128_sub⟩
instance : Mul fp128 := ⟨fp128_mul⟩
instance : Div fp128 := ⟨fp128_div⟩
instance : Neg fp128 := ⟨fp128_neg⟩

def fp32_isFinite (x : fp32) : Prop := is_finite 24 128 x = true
def fp64_isFinite (x : fp64) : Prop := is_finite 53 1024 x = true
def fp128_isFinite (x : fp128) : Prop := is_finite 113 16384 x = true

def fp32_isNaN (x : fp32) : Prop := is_nan 24 128 x = true
def fp64_isNaN (x : fp64) : Prop := is_nan 53 1024 x = true
def fp128_isNaN (x : fp128) : Prop := is_nan 113 16384 x = true

def fp32_isInf (x : fp32) : Prop := match x with | .B754_infinity _ => True | _ => False
def fp64_isInf (x : fp64) : Prop := match x with | .B754_infinity _ => True | _ => False
def fp128_isInf (x : fp128) : Prop := match x with | .B754_infinity _ => True | _ => False

def fp32_compare : fp32 -> fp32 -> Option Ordering := Bcompare 24 128
def fp64_compare : fp64 -> fp64 -> Option Ordering := Bcompare 53 1024
def fp128_compare : fp128 -> fp128 -> Option Ordering := Bcompare 113 16384

def fp32_eq (x y : fp32) : Prop := fp32_compare x y = some .eq
def fp32_ne (x y : fp32) : Prop := fp32_compare x y ≠ some .eq
def fp32_lt (x y : fp32) : Prop := fp32_compare x y = some .lt
def fp32_le (x y : fp32) : Prop :=
  match fp32_compare x y with
  | some .lt | some .eq => True
  | _ => False
def fp32_gt (x y : fp32) : Prop := fp32_compare x y = some .gt
def fp32_ge (x y : fp32) : Prop :=
  match fp32_compare x y with
  | some .gt | some .eq => True
  | _ => False

def fp64_eq (x y : fp64) : Prop := fp64_compare x y = some .eq
def fp64_ne (x y : fp64) : Prop := fp64_compare x y ≠ some .eq
def fp64_lt (x y : fp64) : Prop := fp64_compare x y = some .lt
def fp64_le (x y : fp64) : Prop :=
  match fp64_compare x y with
  | some .lt | some .eq => True
  | _ => False
def fp64_gt (x y : fp64) : Prop := fp64_compare x y = some .gt
def fp64_ge (x y : fp64) : Prop :=
  match fp64_compare x y with
  | some .gt | some .eq => True
  | _ => False

def fp128_eq (x y : fp128) : Prop := fp128_compare x y = some .eq
def fp128_ne (x y : fp128) : Prop := fp128_compare x y ≠ some .eq
def fp128_lt (x y : fp128) : Prop := fp128_compare x y = some .lt
def fp128_le (x y : fp128) : Prop :=
  match fp128_compare x y with
  | some .lt | some .eq => True
  | _ => False
def fp128_gt (x y : fp128) : Prop := fp128_compare x y = some .gt
def fp128_ge (x y : fp128) : Prop :=
  match fp128_compare x y with
  | some .gt | some .eq => True
  | _ => False

instance : LT fp32 := ⟨fp32_lt⟩
instance : LE fp32 := ⟨fp32_le⟩
instance : LT fp64 := ⟨fp64_lt⟩
instance : LE fp64 := ⟨fp64_le⟩
instance : LT fp128 := ⟨fp128_lt⟩
instance : LE fp128 := ⟨fp128_le⟩

def fp32_of_bits (z : Int) : fp32 := b32_of_bits z
def fp64_of_bits (z : Int) : fp64 := b64_of_bits z
def fp128_of_bits (z : Int) : fp128 :=
  binary_float_of_bits 112 15 (by decide) (by decide) (by decide) z

def bits_of_fp32 (x : fp32) : Int := bits_of_b32 x
def bits_of_fp64 (x : fp64) : Int := bits_of_b64 x
def bits_of_fp128 (x : fp128) : Int := bits_of_binary_float 112 15 x

def bits_of_float_value (x : fp32) : Option Int := some (bits_of_fp32 x)
def bits_of_double_value (x : fp64) : Option Int := some (bits_of_fp64 x)
def bits_of_long_double_value (x : fp128) : Option Int := some (bits_of_fp128 x)

def max_unsigned_128 : Int := Z.pow 2 128 - 1

theorem bits_of_float_value_range :
    forall v z, bits_of_float_value v = some z -> 0 <= z ∧ z <= Int.max_unsigned := by
  intro v z h
  simp only [bits_of_float_value, Option.some.injEq] at h
  subst z
  constructor
  · exact (bits_of_binary_float_range 23 8 (by decide) (by decide) v).1
  · have hlt := (bits_of_binary_float_range 23 8
      (by decide) (by decide) v).2
    change bits_of_fp32 v < 4294967296 at hlt
    change bits_of_fp32 v <= 4294967295
    omega

theorem bits_of_double_value_range :
    forall v z, bits_of_double_value v = some z -> 0 <= z ∧ z <= Int64.max_unsigned := by
  intro v z h
  simp only [bits_of_double_value, Option.some.injEq] at h
  subst z
  constructor
  · exact (bits_of_binary_float_range 52 11 (by decide) (by decide) v).1
  · have hlt := (bits_of_binary_float_range 52 11
      (by decide) (by decide) v).2
    change bits_of_fp64 v < 18446744073709551616 at hlt
    change bits_of_fp64 v <= 18446744073709551615
    omega

theorem bits_of_long_double_value_range :
    forall v z, bits_of_long_double_value v = some z ->
      0 <= z ∧ z <= max_unsigned_128 := by
  intro v z h
  simp only [bits_of_long_double_value, Option.some.injEq] at h
  subst z
  constructor
  · exact (bits_of_binary_float_range 112 15 (by decide) (by decide) v).1
  · have hlt := (bits_of_binary_float_range 112 15
      (by decide) (by decide) v).2
    set_option maxRecDepth 100000 in
      change bits_of_fp128 v < 340282366920938463463374607431768211456 at hlt
    change bits_of_fp128 v <= max_unsigned_128
    have hmax : max_unsigned_128 = 340282366920938463463374607431768211455 := by
      set_option maxRecDepth 100000 in
        rfl
    rw [hmax]
    omega

def fexp32 : Int -> Int := FLT_exp (-149) 24
def fexp64 : Int -> Int := FLT_exp (-1074) 53
def fexp128 : Int -> Int := FLT_exp (-16494) 113

noncomputable def rounded32 (m : mode) (r : Real) : Real :=
  round radix2 fexp32 (round_mode m) r

noncomputable def rounded64 (m : mode) (r : Real) : Real :=
  round radix2 fexp64 (round_mode m) r

noncomputable def rounded128 (m : mode) (r : Real) : Real :=
  round radix2 fexp128 (round_mode m) r

def in_float32_range (m : mode) (r : Real) : Prop :=
  |rounded32 m r| < bpow radix2 128

def in_float64_range (m : mode) (r : Real) : Prop :=
  |rounded64 m r| < bpow radix2 1024

def in_float128_range (m : mode) (r : Real) : Prop :=
  |rounded128 m r| < bpow radix2 16384

theorem rounded32_generic :
    forall m r, generic_format radix2 fexp32 (rounded32 m r) := by
  intro m r
  simpa [fexp32, rounded32] using
    Flocq.Compatibility.IEEEReal.source_round_FLT_generic
      (-149) 24 (by decide) m r

theorem rounded64_generic :
    forall m r, generic_format radix2 fexp64 (rounded64 m r) := by
  intro m r
  simpa [fexp64, rounded64] using
    Flocq.Compatibility.IEEEReal.source_round_FLT_generic
      (-1074) 53 (by decide) m r

theorem rounded128_generic :
    forall m r, generic_format radix2 fexp128 (rounded128 m r) := by
  intro m r
  simpa [fexp128, rounded128] using
    Flocq.Compatibility.IEEEReal.source_round_FLT_generic
      (-16494) 113 (by decide) m r

noncomputable def fp32_of_real (r : Real) : fp32 :=
  let rr := rounded32 mode_NE r
  binary_normalize 24 128 inferInstance inferInstance mode_NE
    (Ztrunc (scaled_mantissa radix2 fexp32 rr))
    (cexp radix2 fexp32 rr) (Raux.Rlt_bool r 0)

noncomputable def fp64_of_real (r : Real) : fp64 :=
  let rr := rounded64 mode_NE r
  binary_normalize 53 1024 inferInstance inferInstance mode_NE
    (Ztrunc (scaled_mantissa radix2 fexp64 rr))
    (cexp radix2 fexp64 rr) (Raux.Rlt_bool r 0)

noncomputable def fp128_of_real (r : Real) : fp128 :=
  let rr := rounded128 mode_NE r
  binary_normalize 113 16384 inferInstance inferInstance mode_NE
    (Ztrunc (scaled_mantissa radix2 fexp128 rr))
    (cexp radix2 fexp128 rr) (Raux.Rlt_bool r 0)

noncomputable def fp32_of_Z (z : Int) : fp32 := fp32_of_real (z : Real)
noncomputable def fp64_of_Z (z : Int) : fp64 := fp64_of_real (z : Real)
noncomputable def fp128_of_Z (z : Int) : fp128 := fp128_of_real (z : Real)

noncomputable def Z_to_fp32 := fp32_of_Z
noncomputable def Z_to_fp64 := fp64_of_Z
noncomputable def Z_to_fp128 := fp128_of_Z

def fp32_to_fp64 (x : fp32) : fp64 :=
  match x with
  | .B754_zero s => .B754_zero s
  | .B754_infinity s => .B754_infinity s
  | .B754_nan _ _ _ => fp64_nan
  | .B754_finite s m e _ =>
      binary_normalize 53 1024 inferInstance inferInstance mode_NE
        (Coq.Floats.SpecFloat.cond_Zopp s m.toInt) e s

def fp64_to_fp32 (x : fp64) : fp32 :=
  match x with
  | .B754_zero s => .B754_zero s
  | .B754_infinity s => .B754_infinity s
  | .B754_nan _ _ _ => fp32_nan
  | .B754_finite s m e _ =>
      binary_normalize 24 128 inferInstance inferInstance mode_NE
        (Coq.Floats.SpecFloat.cond_Zopp s m.toInt) e s

def fp32_to_fp128 (x : fp32) : fp128 :=
  match x with
  | .B754_zero s => .B754_zero s
  | .B754_infinity s => .B754_infinity s
  | .B754_nan _ _ _ => fp128_nan
  | .B754_finite s m e _ =>
      binary_normalize 113 16384 inferInstance inferInstance mode_NE
        (Coq.Floats.SpecFloat.cond_Zopp s m.toInt) e s

def fp64_to_fp128 (x : fp64) : fp128 :=
  match x with
  | .B754_zero s => .B754_zero s
  | .B754_infinity s => .B754_infinity s
  | .B754_nan _ _ _ => fp128_nan
  | .B754_finite s m e _ =>
      binary_normalize 113 16384 inferInstance inferInstance mode_NE
        (Coq.Floats.SpecFloat.cond_Zopp s m.toInt) e s

def fp128_to_fp32 (x : fp128) : fp32 :=
  match x with
  | .B754_zero s => .B754_zero s
  | .B754_infinity s => .B754_infinity s
  | .B754_nan _ _ _ => fp32_nan
  | .B754_finite s m e _ =>
      binary_normalize 24 128 inferInstance inferInstance mode_NE
        (if s then -m.toInt else m.toInt) e s

def fp128_to_fp64 (x : fp128) : fp64 :=
  match x with
  | .B754_zero s => .B754_zero s
  | .B754_infinity s => .B754_infinity s
  | .B754_nan _ _ _ => fp64_nan
  | .B754_finite s m e _ =>
      binary_normalize 53 1024 inferInstance inferInstance mode_NE
        (if s then -m.toInt else m.toInt) e s

section ConversionProofs

open Coq.Floats.SpecFloat Flocq.Core.Generic_fmt Flocq.Core.Raux

private theorem round_ne_generic (fe : Int → Int) (x : Real)
    (hx : generic_format radix2 fe x) : round radix2 fe (round_mode mode_NE) x = x := by
  have hn (n : Int) : round_mode mode_NE (n : Real) = n := by
    norm_num [BinarySingleNaN.round_mode, Round_NE.ZnearestE, Znearest, Zfloor]
  unfold Generic_fmt.round
  rw [scaled_mantissa_generic radix2 fe x hx, hn]
  exact hx.symm

private theorem normalize_ne_finite (p em : Int) [Prec_gt_0 p] [Prec_lt_emax p em]
    (m e : Int) (s : Bool)
    (h : |round radix2 (fexp p em) (round_mode mode_NE) (F2R (Float radix2 m e))| <
      bpow radix2 em) :
    Binary.is_finite p em (binary_normalize p em inferInstance inferInstance mode_NE m e s) = true ∧
    Binary.B2R p em (binary_normalize p em inferInstance inferInstance mode_NE m e s) =
      round radix2 (fexp p em) (round_mode mode_NE) (F2R (Float radix2 m e)) := by
  have hn := Binary.binary_normalize_correct p em inferInstance inferInstance mode_NE m e s
  rw [Rlt_bool_true _ _ h] at hn
  exact ⟨hn.2.1, hn.1⟩

private theorem normalize_widen (sp se tp te : Int)
    [Prec_gt_0 tp] [Prec_lt_emax tp te]
    (hp : sp ≤ tp) (hmin : emin tp te ≤ emin sp se) (hmax : se ≤ te)
    (s : Bool) (m : positive) (e : Int) (hb : bounded sp se m e = true) :
    Binary.is_finite tp te
      (binary_normalize tp te inferInstance inferInstance mode_NE (cond_Zopp s m.toInt) e s) = true ∧
    Binary.B2R tp te
      (binary_normalize tp te inferInstance inferInstance mode_NE (cond_Zopp s m.toInt) e s) =
      F2R (Float radix2 (cond_Zopp s m.toInt) e) := by
  let x : Binary.binary_float sp se := .B754_finite s m e hb
  have hg := generic_inclusion_mag radix2 (fexp sp se) (fexp tp te) (Binary.B2R sp se x)
    (fun _ => by dsimp only [fexp]; omega) (Binary.generic_format_B2R sp se x)
  change generic_format radix2 (fexp tp te) (F2R (Float radix2 (cond_Zopp s m.toInt) e)) at hg
  have hr := round_ne_generic (fexp tp te) _ hg
  have hbound : |F2R (Float radix2 (cond_Zopp s m.toInt) e)| < bpow radix2 te :=
    lt_of_lt_of_le (Binary.abs_B2R_lt_emax sp se x) (bpow_le radix2 se te hmax)
  have hn := normalize_ne_finite tp te (cond_Zopp s m.toInt) e s (by rwa [hr])
  simpa only [hr] using hn

theorem fp32_to_fp64_exact : ∀ x : fp32,
    Binary.is_finite 24 128 x = true →
    Binary.is_finite 53 1024 (fp32_to_fp64 x) = true ∧
    Binary.B2R 53 1024 (fp32_to_fp64 x) = Binary.B2R 24 128 x := by
  intro x hfin
  cases x with
  | B754_zero s => exact ⟨rfl, rfl⟩
  | B754_infinity | B754_nan => contradiction
  | B754_finite s m e hb =>
      exact normalize_widen 24 128 53 1024 (by decide) (by decide) (by decide) s m e hb

theorem fp64_to_fp32_round : ∀ x : fp64,
    Binary.is_finite 53 1024 x = true →
    |rounded32 mode_NE (Binary.B2R 53 1024 x)| < bpow radix2 128 →
    Binary.is_finite 24 128 (fp64_to_fp32 x) = true ∧
    Binary.B2R 24 128 (fp64_to_fp32 x) = rounded32 mode_NE (Binary.B2R 53 1024 x) := by
  intro x hfin hov
  cases x with
  | B754_zero s =>
      refine ⟨rfl, ?_⟩
      exact (round_ne_generic fexp32 0 (generic_format_0 radix2 fexp32)).symm
  | B754_infinity | B754_nan => contradiction
  | B754_finite s m e hb =>
      exact normalize_ne_finite 24 128 (cond_Zopp s m.toInt) e s hov

theorem fp32_to_fp128_exact : ∀ x : fp32,
    Binary.is_finite 24 128 x = true →
    Binary.is_finite 113 16384 (fp32_to_fp128 x) = true ∧
    Binary.B2R 113 16384 (fp32_to_fp128 x) = Binary.B2R 24 128 x := by
  intro x hfin
  cases x with
  | B754_zero s => exact ⟨rfl, rfl⟩
  | B754_infinity | B754_nan => contradiction
  | B754_finite s m e hb =>
      exact normalize_widen 24 128 113 16384 (by decide) (by decide) (by decide) s m e hb

theorem fp64_to_fp128_exact : ∀ x : fp64,
    Binary.is_finite 53 1024 x = true →
    Binary.is_finite 113 16384 (fp64_to_fp128 x) = true ∧
    Binary.B2R 113 16384 (fp64_to_fp128 x) = Binary.B2R 53 1024 x := by
  intro x hfin
  cases x with
  | B754_zero s => exact ⟨rfl, rfl⟩
  | B754_infinity | B754_nan => contradiction
  | B754_finite s m e hb =>
      exact normalize_widen 53 1024 113 16384 (by decide) (by decide) (by decide) s m e hb

theorem fp128_to_fp32_round : ∀ x : fp128,
    Binary.is_finite 113 16384 x = true →
    |rounded32 mode_NE (Binary.B2R 113 16384 x)| < bpow radix2 128 →
    Binary.is_finite 24 128 (fp128_to_fp32 x) = true ∧
    Binary.B2R 24 128 (fp128_to_fp32 x) = rounded32 mode_NE (Binary.B2R 113 16384 x) := by
  intro x hfin hov
  cases x with
  | B754_zero s =>
      refine ⟨rfl, ?_⟩
      exact (round_ne_generic fexp32 0 (generic_format_0 radix2 fexp32)).symm
  | B754_infinity | B754_nan => contradiction
  | B754_finite s m e hb =>
      exact normalize_ne_finite 24 128 (cond_Zopp s m.toInt) e s hov

theorem fp128_to_fp64_round : ∀ x : fp128,
    Binary.is_finite 113 16384 x = true →
    |rounded64 mode_NE (Binary.B2R 113 16384 x)| < bpow radix2 1024 →
    Binary.is_finite 53 1024 (fp128_to_fp64 x) = true ∧
    Binary.B2R 53 1024 (fp128_to_fp64 x) = rounded64 mode_NE (Binary.B2R 113 16384 x) := by
  intro x hfin hov
  cases x with
  | B754_zero s =>
      refine ⟨rfl, ?_⟩
      exact (round_ne_generic fexp64 0 (generic_format_0 radix2 fexp64)).symm
  | B754_infinity | B754_nan => contradiction
  | B754_finite s m e hb =>
      exact normalize_ne_finite 53 1024 (cond_Zopp s m.toInt) e s hov

end ConversionProofs


noncomputable def fp32_to_R (x : fp32) : Option Real :=
  if is_finite 24 128 x then some (B2R 24 128 x) else none

noncomputable def fp64_to_R (x : fp64) : Option Real :=
  if is_finite 53 1024 x then some (B2R 53 1024 x) else none

noncomputable def fp128_to_R (x : fp128) : Option Real :=
  if is_finite 113 16384 x then some (B2R 113 16384 x) else none

noncomputable def fp32_to_R_total (x : fp32) : Real :=
  B2R 24 128 x

noncomputable def fp64_to_R_total (x : fp64) : Real :=
  B2R 53 1024 x

noncomputable def fp128_to_R_total (x : fp128) : Real :=
  B2R 113 16384 x

def fp32_zero : fp32 := fp32_of_bits 0
def fp32_neg_zero : fp32 := fp32_of_bits 2147483648
def fp64_zero : fp64 := fp64_of_bits 0
def fp64_neg_zero : fp64 := fp64_of_bits 9223372036854775808
def fp128_zero : fp128 := fp128_of_bits 0
def fp128_neg_zero : fp128 := fp128_of_bits (Z.pow 2 127)

def fp32_pos_infinity : fp32 := Binary.B754_infinity false
def fp32_neg_infinity : fp32 := Binary.B754_infinity true
def fp64_pos_infinity : fp64 := Binary.B754_infinity false
def fp64_neg_infinity : fp64 := Binary.B754_infinity true
def fp128_pos_infinity : fp128 := Binary.B754_infinity false
def fp128_neg_infinity : fp128 := Binary.B754_infinity true

def FLT_MAX : fp32 := fp32_of_bits 2139095039
def FLT_MIN : fp32 := fp32_of_bits 8388608
def DBL_MAX : fp64 := fp64_of_bits 9218868437227405311
def DBL_MIN : fp64 := fp64_of_bits 4503599627370496
def LDBL_MAX : fp128 := fp128_of_bits (Z.pow 2 127 - Z.pow 2 112)
def LDBL_MIN : fp128 := fp128_of_bits (Z.pow 2 112)

end SimpleC.SL.FloatLib
