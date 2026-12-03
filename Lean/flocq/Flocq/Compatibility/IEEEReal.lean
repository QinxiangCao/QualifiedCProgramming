import Flocq.Core.Core
import Flocq.IEEE754.Binary
import Flocq.Internal.RealRound

namespace Flocq.Compatibility.IEEEReal

/-!
Lean-only proof adapter between source `round` and the existing real-valued
rounding proof kernel. FloatLib uses source definitions; the equality below is
used only to reuse a generic-format proof. Legacy BitVec helpers remain separate
and are not the `Binary` backend. This file has no Coq source-file counterpart.
-/

open Flocq.IEEE754
open Flocq.Core

noncomputable abbrev implementation_round :=
  Flocq.Internal.RealRound.roundWithFexp
abbrev implementation_generic_format :=
  Flocq.Internal.RealRound.genericFormat
abbrev implementation_generic_format_round_FLT :=
  Flocq.Internal.RealRound.roundWithFexp_generic
noncomputable abbrev binary_normalize := Flocq.Internal.RealRound.ofReal
noncomputable abbrev finite_to_real {fmt : Flocq.Internal.IEEE.Format} (x : Flocq.Internal.IEEE.BinaryFloat fmt) : Real :=
  Flocq.Internal.RealRound.finiteToReal x
noncomputable abbrev to_real? {fmt : Flocq.Internal.IEEE.Format} (x : Flocq.Internal.IEEE.BinaryFloat fmt) : Option Real :=
  Flocq.Internal.RealRound.toReal? x
noncomputable abbrev to_real_total {fmt : Flocq.Internal.IEEE.Format} (x : Flocq.Internal.IEEE.BinaryFloat fmt) : Real :=
  Flocq.Internal.RealRound.toRealTotal x

private theorem mag_val_eq (beta : radix) (x : Real) :
    (mag beta x).mag_val =
      if x = 0 then 0 else Int.log beta.radix_val.toNat |x| + 1 := by
  by_cases hx : x = 0 <;> simp [mag, hx]

theorem round_FLT_generic_format (emin : Int) (precision : Nat)
    (hp : 0 < precision) (m : mode) (x : Real) :
    generic_format radix2 (FLT_exp emin (Int.ofNat precision))
      (Flocq.Internal.RealRound.roundWithFexp
        (Flocq.Internal.RealRound.fltExp emin precision) m x) := by
  simpa [generic_format, F2R, scaled_mantissa, cexp, mag_val_eq,
    radix2, bpow, Ztrunc,
    FLT_exp, Flocq.Internal.RealRound.genericFormat,
    Flocq.Internal.RealRound.f2r, Flocq.Internal.RealRound.scaledMantissa,
    Flocq.Internal.RealRound.cexp, Flocq.Internal.RealRound.magnitude,
    Flocq.Internal.RealRound.floorLog2, Flocq.Internal.RealRound.pow2,
    Flocq.Internal.RealRound.trunc, Flocq.Internal.RealRound.fltExp,
    Flocq.Internal.RealRound.abs] using
      Flocq.Internal.RealRound.roundWithFexp_generic emin precision hp m x

open Flocq.Calc.Bracket Flocq.Calc.Round Flocq.IEEE754.BinarySingleNaN
open Flocq.Core.Raux Flocq.Core.Generic_fmt Flocq.Core.Defs
open Coq.Floats.SpecFloat (cond_Zopp)

private theorem roundMagnitude_choice (md : mode) (s : Bool) (x : Real) (n : Int)
    (l : location) (h : inbetween_int n x l) :
    Flocq.Internal.RealRound.Internal.roundMagnitude md s x = choice_mode md s n l := by
  have hf : Int.floor x = n := inbetween_int_DN x n l h
  unfold Flocq.Internal.RealRound.Internal.roundMagnitude
  rw [hf]
  dsimp only
  cases h with
  | inbetween_Exact hx =>
    rw [hx, sub_self]
    cases md <;> cases s <;> norm_num [choice_mode, cond_incr, round_N, round_sign_DN, round_sign_UP]
  | inbetween_Inexact c hb hc =>
    have hz : x - (n : Real) ≠ 0 := by linarith [hb.1]
    cases c with
    | lt =>
      have hh : x - (n : Real) < 1 / 2 := by
        have := Rcompare_Lt_inv _ _ hc
        push_cast at this
        linarith
      cases md <;> cases s <;>
        simp only [choice_mode, cond_incr, round_N, round_sign_DN, round_sign_UP,
          hz, hh, ↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false]
    | eq =>
      have hh : x - (n : Real) = 1 / 2 := by
        have := Rcompare_Eq_inv _ _ hc
        push_cast at this
        linarith
      cases md <;> cases s <;>
        simp [choice_mode, cond_incr, round_N, round_sign_DN, round_sign_UP, hh]
    | gt =>
      have hh : 1 / 2 < x - (n : Real) := by
        have := Rcompare_Gt_inv _ _ hc
        push_cast at this
        linarith
      cases md <;> cases s <;>
        simp only [choice_mode, cond_incr, round_N, round_sign_DN, round_sign_UP,
          hz, hh, not_lt.mpr hh.le, ↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false]

theorem source_round_eq_implementation (fexp : Int → Int) (md : mode) (x : Real) :
    round radix2 fexp (round_mode md) x = implementation_round fexp md x := by
  by_cases hx : x = 0
  · subst x
    cases md <;>
      simp [Flocq.Core.Generic_fmt.round, F2R, scaled_mantissa, round_mode, Zfloor, Zceil, Ztrunc,
        Flocq.Core.Round_NE.ZnearestE, ZnearestA, Znearest, implementation_round,
        Flocq.Internal.RealRound.roundWithFexp]
  let e := cexp radix2 fexp x
  let q := |x| / bpow radix2 e
  let n := Int.floor q
  let l := inbetween_loc (n : Real) ((n + 1 : Int) : Real) q
  have hq : inbetween_int n q l := by
    apply inbetween_spec
    exact ⟨Int.floor_le q, by simpa only [Int.cast_add, Int.cast_one] using Int.lt_floor_add_one q⟩
  have hfloat : inbetween_float radix2 n e |x| l := by
    have h := inbetween_mult_compat _ _ _ l (bpow radix2 e) (bpow_gt_0 radix2 e) hq
    rw [show q * bpow radix2 e = |x| from div_mul_cancel₀ _ (ne_of_gt (bpow_gt_0 radix2 e))] at h
    exact h
  have hround := inbetween_float_round_sign radix2 fexp (round_mode md) (choice_mode md)
    (round_mode_choice_mode md) x n l hfloat
  have hchoice := roundMagnitude_choice md (Rlt_bool x 0) q n l hq
  have hsign : Rlt_bool x 0 = decide (x < 0) := by
    by_cases hs : x < 0
    · rw [Rlt_bool_true _ _ hs, decide_eq_true hs]
    · rw [Rlt_bool_false _ _ (le_of_not_gt hs), decide_eq_false hs]
  have he : e = fexp (Int.log 2 |x| + 1) := by
    dsimp [e, cexp]
    rw [mag_val_eq]
    simp only [hx, ↓reduceIte, radix2]
    rfl
  rw [hround, ← hchoice, hsign]
  unfold implementation_round Flocq.Internal.RealRound.roundWithFexp
  rw [if_neg hx]
  change F2R (Float radix2 (cond_Zopp (decide (x < 0))
    (Flocq.Internal.RealRound.Internal.roundMagnitude md (decide (x < 0)) q)) e) = _
  dsimp [q, F2R, cond_Zopp, bpow, radix2, Flocq.Internal.RealRound.abs,
    Flocq.Internal.RealRound.floorLog2, Flocq.Internal.RealRound.pow2]
  rw [he]
  split <;> first | rfl | simp only [Int.cast_neg, neg_mul, Int.cast_ofNat]

theorem source_round_FLT_generic (emin : Int) (precision : Nat) (hp : 0 < precision)
    (md : mode) (x : Real) :
    generic_format radix2 (FLT_exp emin (precision : Int))
      (round radix2 (FLT_exp emin (precision : Int)) (round_mode md) x) := by
  rw [source_round_eq_implementation]
  exact round_FLT_generic_format emin precision hp md x

end Flocq.Compatibility.IEEEReal
