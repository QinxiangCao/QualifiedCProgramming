import Flocq.Core.FLX
import Flocq.Core.Round_NE
import Flocq.Calc.Round
import Flocq.Core.Digits

namespace Flocq.IEEE754.BinarySingleNaN

open Flocq.Core.FLX Flocq.Core.Round_NE Flocq.Core.Raux Flocq.Core.Generic_fmt
open Flocq.Core.Zaux Flocq.Core.Defs Coq.Numbers.BinNums Coq.Floats.SpecFloat Flocq.Calc.Round
open Flocq.Core.Float_prop Flocq.Core.Digits
open Flocq.Calc.Bracket hiding location

/-! Source-shaped data and integer computation from
`flocq/src/IEEE754/BinarySingleNaN.v`. The rounding/normalization slice includes
its full real correctness proofs. Payload-carrying `Binary` delegates to this
integer kernel; private arithmetic validity proofs do not change its algorithms.
-/

noncomputable def SF2R (beta : radix) : spec_float → Real
  | S754_finite s m e => F2R (Float beta (cond_Zopp s m.toInt) e)
  | _ => 0

inductive binary_float (prec emax : Int) : Type where
  | B754_zero (s : Bool)
  | B754_infinity (s : Bool)
  | B754_nan
  | B754_finite (s : Bool) (m : positive) (e : Int)
      (h : bounded prec emax m e = true)
  deriving DecidableEq, Repr

export binary_float (B754_zero B754_infinity B754_nan B754_finite)

variable (prec emax : Int)

def SF2B {prec emax : Int} : (x : spec_float) → valid_binary prec emax x = true → binary_float prec emax
  | S754_zero s, _ => B754_zero s
  | S754_infinity s, _ => B754_infinity s
  | S754_nan, _ => B754_nan
  | S754_finite s m e, h => B754_finite s m e h

def SF2B' {prec emax : Int} : spec_float → binary_float prec emax
  | S754_zero s => B754_zero s
  | S754_infinity s => B754_infinity s
  | S754_nan => B754_nan
  | S754_finite s m e =>
      if h : bounded prec emax m e = true then B754_finite s m e h else B754_nan

def B2SF {prec emax : Int} : binary_float prec emax → spec_float
  | B754_zero s => S754_zero s
  | B754_infinity s => S754_infinity s
  | B754_nan => S754_nan
  | B754_finite s m e _ => S754_finite s m e

noncomputable def B2R {prec emax : Int} : binary_float prec emax → Real
  | B754_finite s m e _ => F2R (Float radix2 (cond_Zopp s m.toInt) e)
  | _ => 0

theorem SF2R_B2SF (x : binary_float prec emax) :
    SF2R radix2 (@B2SF prec emax x) = @B2R prec emax x := by cases x <;> rfl

theorem B2SF_SF2B (x : spec_float) (hx : valid_binary prec emax x = true) :
    @B2SF prec emax (@SF2B prec emax x hx) = x := by cases x <;> rfl

theorem valid_binary_B2SF (x : binary_float prec emax) :
    valid_binary prec emax (@B2SF prec emax x) = true := by
  cases x <;> first | rfl | assumption

theorem SF2B_B2SF (x : binary_float prec emax)
    (h : valid_binary prec emax (@B2SF prec emax x) = true) :
    @SF2B prec emax (@B2SF prec emax x) h = x := by cases x <;> rfl

theorem SF2B_B2SF_valid (x : binary_float prec emax) :
    @SF2B prec emax (@B2SF prec emax x) (valid_binary_B2SF prec emax x) = x :=
  SF2B_B2SF prec emax x _

theorem B2R_SF2B (x : spec_float) (hx : valid_binary prec emax x = true) :
    @B2R prec emax (@SF2B prec emax x hx) = SF2R radix2 x := by cases x <;> rfl

theorem match_SF2B {T : Sort u} (fz fi : Bool → T) (fn : T)
    (ff : Bool → positive → Int → T) (x : spec_float)
    (hx : valid_binary prec emax x = true) :
    (match @SF2B prec emax x hx with
      | B754_zero s => fz s
      | B754_infinity s => fi s
      | B754_nan => fn
      | B754_finite s m e _ => ff s m e) =
    (match x with
      | S754_zero s => fz s
      | S754_infinity s => fi s
      | S754_nan => fn
      | S754_finite s m e => ff s m e) := by cases x <;> rfl

private theorem positive_mag (mx : positive) (ex : Int) :
    (mag radix2 (F2R (Float radix2 mx.toInt ex)) : Int) = (digits2_pos mx).toInt + ex := by
  have hd : (digits2_pos mx).toInt = (Flocq.Core.Digits.digits2_Pnat mx + 1 : Nat) := by
    induction mx with
    | xH => rfl
    | xO p ih => simpa [digits2_pos, Flocq.Core.Digits.digits2_Pnat, positive.toInt,
        positive.toNat_succ] using ih
    | xI p ih => simpa [digits2_pos, Flocq.Core.Digits.digits2_Pnat, positive.toInt,
        positive.toNat_succ] using ih
  have hm : 0 < mx.toInt := by change 0 < (mx.toNat : Int); exact_mod_cast mx.toNat_pos
  have hb := Flocq.Core.Digits.digits2_Pnat_correct mx
  have hlo : (2 : Real) ^ Flocq.Core.Digits.digits2_Pnat mx ≤ (mx.toInt : Real) := by
    exact_mod_cast hb.1
  have hhi : (mx.toInt : Real) < (2 : Real) ^ (Flocq.Core.Digits.digits2_Pnat mx + 1) := by
    exact_mod_cast hb.2
  apply mag_unique
  rw [abs_of_pos (Flocq.Core.Float_prop.F2R_gt_0 radix2 _ hm)]
  have he : (digits2_pos mx).toInt + ex - 1 =
      (Flocq.Core.Digits.digits2_Pnat mx : Int) + ex := by omega
  rw [he, bpow_plus, bpow_plus]
  constructor
  · apply mul_le_mul_of_nonneg_right _ (bpow_ge_0 radix2 ex)
    simpa only [bpow, radix2, Int.cast_ofNat, zpow_natCast] using hlo
  · apply mul_lt_mul_of_pos_right _ (bpow_gt_0 radix2 ex)
    rw [hd]
    simpa only [bpow, radix2, Int.cast_ofNat, zpow_natCast] using hhi

theorem canonical_canonical_mantissa (sx : Bool) (mx : positive) (ex : Int)
    (h : canonical_mantissa prec emax mx ex = true) :
    canonical radix2 (fexp prec emax) (Float radix2 (cond_Zopp sx mx.toInt) ex) := by
  have hc := of_decide_eq_true h
  unfold canonical cexp
  change ex = fexp prec emax (mag radix2 (F2R (Float radix2 (cond_Zopp sx mx.toInt) ex)) : Int)
  cases sx with
  | false =>
    change ex = fexp prec emax (mag radix2 (F2R (Float radix2 mx.toInt ex)) : Int)
    rw [positive_mag]
    exact hc.symm
  | true =>
    change ex = fexp prec emax (mag radix2 (F2R (Float radix2 (-mx.toInt) ex)) : Int)
    rw [Flocq.Core.Float_prop.F2R_Zopp, mag_opp, positive_mag]
    exact hc.symm

theorem canonical_bounded (sx : Bool) (mx : positive) (ex : Int)
    (h : bounded prec emax mx ex = true) :
    canonical radix2 (fexp prec emax) (Float radix2 (cond_Zopp sx mx.toInt) ex) := by
  have hh : canonical_mantissa prec emax mx ex = true ∧ decide (ex ≤ emax - prec) = true := by
    simpa only [bounded, Bool.and_eq_true] using h
  exact canonical_canonical_mantissa prec emax sx mx ex hh.1

theorem generic_format_B2R (x : binary_float prec emax) :
    generic_format radix2 (fexp prec emax) (B2R x) := by
  cases x with
  | B754_zero | B754_infinity | B754_nan => exact generic_format_0 _ _
  | B754_finite s m e h =>
    exact generic_format_canonical _ _ _ (canonical_bounded prec emax s m e h)

theorem bounded_lt_emax (mx : positive) (ex : Int) (h : bounded prec emax mx ex = true) :
    F2R (Float radix2 mx.toInt ex) < bpow radix2 emax := by
  have hmpos : 0 < mx.toInt := by change 0 < (mx.toNat : Int); exact_mod_cast mx.toNat_pos
  have hh : canonical_mantissa prec emax mx ex = true ∧ decide (ex ≤ emax - prec) = true := by
    simpa only [bounded, Bool.and_eq_true] using h
  obtain ⟨hc, he⟩ := hh
  have hc' := of_decide_eq_true hc
  have he' := of_decide_eq_true he
  have hm := (mag radix2 (F2R (Float radix2 mx.toInt ex))).mag_bound
    (Flocq.Core.Float_prop.F2R_neq_0 radix2 _ (ne_of_gt hmpos))
  rw [positive_mag, abs_of_pos (Flocq.Core.Float_prop.F2R_gt_0 radix2 _ hmpos)] at hm
  apply lt_of_lt_of_le hm.2
  apply bpow_le
  change max ((digits2_pos mx).toInt + ex - prec) (emin prec emax) = ex at hc'
  omega

theorem abs_B2R_lt_emax (x : binary_float prec emax) :
    |B2R x| < bpow radix2 emax := by
  cases x with
  | B754_zero | B754_infinity | B754_nan =>
      simpa only [B2R, abs_zero] using bpow_gt_0 radix2 emax
  | B754_finite s m e h =>
      have hm : 0 < F2R (Float radix2 m.toInt e) :=
        F2R_gt_0 radix2 _ m.toInt_pos
      cases s <;>
        simpa only [B2R, cond_Zopp, Bool.false_eq_true, ↓reduceIte, F2R_Zopp,
          abs_neg, abs_of_pos hm] using bounded_lt_emax prec emax m e h

theorem B2SF_inj (x y : binary_float prec emax)
    (h : @B2SF prec emax x = @B2SF prec emax y) : x = y := by
  have hx := SF2B_B2SF_valid prec emax x
  have hy := SF2B_B2SF_valid prec emax y
  rw [← hx, ← hy]
  congr 1

theorem SF2B'_B2SF (x : binary_float prec emax) :
    @SF2B' prec emax (@B2SF prec emax x) = x := by
  cases x <;> simp only [B2SF, SF2B']
  rename_i h
  simp only [h, ↓reduceDIte]

def is_finite_strict {prec emax : Int} : binary_float prec emax → Bool
  | B754_finite _ _ _ _ => true
  | _ => false

def is_finite_strict_SF : spec_float → Bool
  | S754_finite _ _ _ => true
  | _ => false

theorem is_finite_strict_B2R (x : binary_float prec emax)
    (h : @B2R prec emax x ≠ 0) : @is_finite_strict prec emax x = true := by
  cases x <;> first | rfl | exact False.elim (h rfl)

theorem is_finite_strict_SF2B (x : spec_float) (hx : valid_binary prec emax x = true) :
    @is_finite_strict prec emax (@SF2B prec emax x hx) = is_finite_strict_SF x := by
  cases x <;> rfl

def Bsign {prec emax : Int} : binary_float prec emax → Bool
  | B754_nan => false
  | B754_zero s | B754_infinity s | B754_finite s _ _ _ => s

def sign_SF : spec_float → Bool
  | S754_nan => false
  | S754_zero s | S754_infinity s | S754_finite s _ _ => s

theorem Bsign_SF2B (x : spec_float) (h : valid_binary prec emax x = true) :
    @Bsign prec emax (@SF2B prec emax x h) = sign_SF x := by cases x <;> rfl

def is_finite {prec emax : Int} : binary_float prec emax → Bool
  | B754_finite _ _ _ _ | B754_zero _ => true
  | _ => false

def is_finite_SF : spec_float → Bool
  | S754_finite _ _ _ | S754_zero _ => true
  | _ => false

theorem is_finite_SF2B (x : spec_float) (hx : valid_binary prec emax x = true) :
    @is_finite prec emax (@SF2B prec emax x hx) = is_finite_SF x := by cases x <;> rfl

theorem is_finite_SF_B2SF (x : binary_float prec emax) :
    is_finite_SF (@B2SF prec emax x) = @is_finite prec emax x := by cases x <;> rfl

def is_nan {prec emax : Int} : binary_float prec emax → Bool
  | B754_nan => true
  | _ => false

def is_nan_SF : spec_float → Bool
  | S754_nan => true
  | _ => false

theorem is_nan_SF2B (x : spec_float) (hx : valid_binary prec emax x = true) :
    @is_nan prec emax (@SF2B prec emax x hx) = is_nan_SF x := by cases x <;> rfl

theorem is_nan_SF_B2SF (x : binary_float prec emax) :
    is_nan_SF (@B2SF prec emax x) = @is_nan prec emax x := by cases x <;> rfl

def erase {prec emax : Int} : binary_float prec emax → binary_float prec emax
  | B754_zero s => B754_zero s
  | B754_infinity s => B754_infinity s
  | B754_nan => B754_nan
  | B754_finite s m e h => B754_finite s m e h

theorem erase_correct (x : binary_float prec emax) : @erase prec emax x = x := by
  cases x <;> rfl

def Bopp {prec emax : Int} : binary_float prec emax → binary_float prec emax
  | B754_nan => B754_nan
  | B754_infinity s => B754_infinity (!s)
  | B754_finite s m e h => B754_finite (!s) m e h
  | B754_zero s => B754_zero (!s)

theorem Bopp_involutive (x : binary_float prec emax) : Bopp (Bopp x) = x := by
  cases x <;> simp [Bopp]

theorem B2R_Bopp (x : binary_float prec emax) : B2R (Bopp x) = -B2R x := by
  cases x with
  | B754_zero s | B754_infinity s | B754_nan => simp [Bopp, B2R]
  | B754_finite s m e h =>
      cases s <;> simp [Bopp, B2R, cond_Zopp, F2R]

theorem is_nan_Bopp (x : binary_float prec emax) : is_nan (Bopp x) = is_nan x := by
  cases x <;> rfl

theorem is_finite_Bopp (x : binary_float prec emax) : is_finite (Bopp x) = is_finite x := by
  cases x <;> rfl

theorem is_finite_strict_Bopp (x : binary_float prec emax) :
    is_finite_strict (Bopp x) = is_finite_strict x := by cases x <;> rfl

theorem Bsign_Bopp (x : binary_float prec emax) (h : is_nan x = false) :
    Bsign (Bopp x) = !Bsign x := by cases x <;> first | rfl | contradiction

def Babs {prec emax : Int} : binary_float prec emax → binary_float prec emax
  | B754_nan => B754_nan
  | B754_infinity _ => B754_infinity false
  | B754_finite _ m e h => B754_finite false m e h
  | B754_zero _ => B754_zero false

theorem B2R_Babs (x : binary_float prec emax) : B2R (Babs x) = |B2R x| := by
  cases x with
  | B754_zero s | B754_infinity s | B754_nan => simp [Babs, B2R]
  | B754_finite s m e h =>
      have hm : (0 : Real) ≤ m.toInt := by
        simp only [positive.toInt, Int.cast_natCast]
        exact Nat.cast_nonneg _
      have hb : (0 : Real) ≤ bpow radix2 e := by
        unfold bpow
        exact le_of_lt (zpow_pos (by norm_num [radix2]) e)
      cases s <;> simp [Babs, B2R, cond_Zopp, F2R, abs_mul,
        abs_of_nonneg hm, abs_of_nonneg hb]

theorem is_nan_Babs (x : binary_float prec emax) : is_nan (Babs x) = is_nan x := by
  cases x <;> rfl

theorem is_finite_Babs (x : binary_float prec emax) : is_finite (Babs x) = is_finite x := by
  cases x <;> rfl

theorem is_finite_strict_Babs (x : binary_float prec emax) :
    is_finite_strict (Babs x) = is_finite_strict x := by cases x <;> rfl

theorem Bsign_Babs (x : binary_float prec emax) : Bsign (Babs x) = false := by
  cases x <;> rfl

theorem Babs_idempotent (x : binary_float prec emax) : Babs (Babs x) = Babs x := by
  cases x <;> rfl

theorem Babs_Bopp (x : binary_float prec emax) : Babs (Bopp x) = Babs x := by
  cases x <;> rfl

def Bcompare {prec emax : Int} (f1 f2 : binary_float prec emax) : Option Ordering :=
  SFcompare (B2SF f1) (B2SF f2)

def Beqb {prec emax : Int} (f1 f2 : binary_float prec emax) : Bool :=
  SFeqb (B2SF f1) (B2SF f2)

theorem Beqb_refl (f : binary_float prec emax) : Beqb f f = !is_nan f := by
  cases f with
  | B754_zero s | B754_infinity s => cases s <;> rfl
  | B754_nan => rfl
  | B754_finite s m e h =>
      cases s <;> simp [Beqb, B2SF, SFeqb, SFcompare, is_nan]

def Bltb {prec emax : Int} (f1 f2 : binary_float prec emax) : Bool :=
  SFltb (B2SF f1) (B2SF f2)

def Bleb {prec emax : Int} (f1 f2 : binary_float prec emax) : Bool :=
  SFleb (B2SF f1) (B2SF f2)

inductive mode where
  | mode_NE
  | mode_ZR
  | mode_DN
  | mode_UP
  | mode_NA

export mode (mode_NE mode_ZR mode_DN mode_UP mode_NA)

class Prec_lt_emax (prec emax : Int) : Prop where
  prec_lt_emax : prec < emax

abbrev Build_Prec_lt_emax (prec emax : Int)
    (h : prec < emax) : Prec_lt_emax prec emax :=
  ⟨h⟩

theorem emin_lt_emax (prec_gt_0_ : Prec_gt_0 prec) (prec_lt_emax_ : Prec_lt_emax prec emax) :
    emin prec emax < emax := by
  have := prec_gt_0_.prec_gt_0
  have := prec_lt_emax_.prec_lt_emax
  unfold emin
  omega

theorem fexp_emax (prec_gt_0_ : Prec_gt_0 prec) (prec_lt_emax_ : Prec_lt_emax prec emax) :
    fexp prec emax emax = emax - prec := by
  have := prec_gt_0_.prec_gt_0
  have := prec_lt_emax_.prec_lt_emax
  unfold fexp emin
  omega

theorem bounded_canonical_lt_emax
    (prec_gt_0_ : Prec_gt_0 prec) (prec_lt_emax_ : Prec_lt_emax prec emax)
    (mx : positive) (ex : Int)
    (hc : canonical radix2 (fexp prec emax) (Float radix2 mx.toInt ex))
    (hb : F2R (Float radix2 mx.toInt ex) < bpow radix2 emax) :
    bounded prec emax mx ex = true := by
  have hmpos : 0 < mx.toInt := by change 0 < (mx.toNat : Int); exact_mod_cast mx.toNat_pos
  change ex = fexp prec emax (mag radix2 (F2R (Float radix2 mx.toInt ex)) : Int) at hc
  rw [positive_mag] at hc
  have hm := (mag radix2 (F2R (Float radix2 mx.toInt ex))).mag_bound
    (Flocq.Core.Float_prop.F2R_neq_0 radix2 _ (ne_of_gt hmpos))
  rw [positive_mag, abs_of_pos (Flocq.Core.Float_prop.F2R_gt_0 radix2 _ hmpos)] at hm
  have hd := lt_bpow radix2 _ _ (lt_of_le_of_lt hm.1 hb)
  have he := fexp_emax prec emax prec_gt_0_ prec_lt_emax_
  have he' : ex ≤ emax - prec := by unfold fexp at hc he; omega
  simp only [bounded, canonical_mantissa, hc.symm, decide_true, he', Bool.and_self]

noncomputable def round_mode : mode -> Real -> Int
  | mode_NE => Flocq.Core.Round_NE.ZnearestE
  | mode_ZR => Flocq.Core.Raux.Ztrunc
  | mode_DN => Flocq.Core.Raux.Zfloor
  | mode_UP => Flocq.Core.Raux.Zceil
  | mode_NA => Flocq.Core.Generic_fmt.ZnearestA

def choice_mode (m : mode) (sx : Bool) (mx : Int) (lx : location) : Int :=
  match m with
  | mode_NE => cond_incr (round_N (!(decide (mx % 2 = 0))) lx) mx
  | mode_ZR => mx
  | mode_DN => cond_incr (round_sign_DN sx lx) mx
  | mode_UP => cond_incr (round_sign_UP sx lx) mx
  | mode_NA => cond_incr (round_N true lx) mx

theorem le_choice_mode_le (m : mode) (sx : Bool) (mx : Int) (lx : location) :
    mx ≤ choice_mode m sx mx lx ∧ choice_mode m sx mx lx ≤ mx + 1 := by
  cases m <;> simp only [choice_mode] <;>
    first | exact le_cond_incr_le _ _ | exact ⟨Int.le_refl _, by omega⟩

theorem round_mode_choice_mode (md : mode) (x : Real) (m : Int) (l : location)
    (h : Flocq.Calc.Bracket.inbetween_int m |x| l) :
    round_mode md x = cond_Zopp (Rlt_bool x 0) (choice_mode md (Rlt_bool x 0) m l) := by
  cases md
  · exact inbetween_int_NE_sign x m l h
  · exact inbetween_int_ZR_sign x m l h
  · exact inbetween_int_DN_sign x m l h
  · exact inbetween_int_UP_sign x m l h
  · exact inbetween_int_NA_sign x m l h

def overflow_to_inf (m : mode) (s : Bool) : Bool :=
  match m with
  | mode_NE | mode_NA => true
  | mode_ZR => false
  | mode_UP => !s
  | mode_DN => s

def binary_overflow (m : mode) (s : Bool) : spec_float :=
  if overflow_to_inf m s then S754_infinity s
  else S754_finite s (positive.ofInt (if 0 ≤ prec then 2 ^ prec.toNat - 1 else -1))
    (emax - prec)

theorem is_nan_binary_overflow (mode : mode) (s : Bool) :
    is_nan_SF (binary_overflow prec emax mode s) = false := by
  unfold binary_overflow
  split <;> rfl

def binary_fit_aux (mode : mode) (sx : Bool) (mx : positive) (ex : Int) : spec_float :=
  if ex ≤ emax - prec then S754_finite sx mx ex else binary_overflow prec emax mode sx

def binary_round_aux (mode : mode) (sx : Bool) (mx ex : Int) (lx : location) : spec_float :=
  let (mrs', e') := shr_fexp prec emax mx ex lx
  let (mrs'', e'') := shr_fexp prec emax
    (choice_mode mode sx mrs'.shr_m (loc_of_shr_record mrs')) e' loc_Exact
  if mrs''.shr_m = 0 then S754_zero sx
  else if 0 < mrs''.shr_m then binary_fit_aux prec emax mode sx (positive.ofInt mrs''.shr_m) e''
  else S754_nan

def shl_align_fexp (mx : positive) (ex : Int) : positive × Int :=
  shl_align mx ex (fexp prec emax ((digits2_pos mx).toInt + ex))

def binary_round (m : mode) (sx : Bool) (mx : positive) (ex : Int) : spec_float :=
  let (mz, ez) := shl_align_fexp prec emax mx ex
  binary_round_aux prec emax m sx mz.toInt ez loc_Exact

theorem shr_m_shr_record_of_loc (m : Int) (l : location) :
    (shr_record_of_loc m l).shr_m = m := by
  cases l with
  | loc_Exact => rfl
  | loc_Inexact c => cases c <;> rfl

theorem loc_of_shr_record_of_loc (m : Int) (l : location) :
    loc_of_shr_record (shr_record_of_loc m l) = l := by
  cases l with
  | loc_Exact => rfl
  | loc_Inexact c => cases c <;> rfl

private theorem digits2_positive (m : positive) : Zdigits2 m.toInt = (digits2_pos m).toInt := by
  rw [Zdigits2, if_neg (ne_of_gt m.toInt_pos)]
  rw [show m.toInt.natAbs = m.toNat from rfl, positive.ofNat_toNat]

private theorem digits2_bounds (m : Int) (hm : 0 < m) :
    bpow radix2 (Zdigits2 m - 1) ≤ (m : Real) ∧ (m : Real) < bpow radix2 (Zdigits2 m) := by
  let p := positive.ofInt m
  have hp : p.toInt = m := positive.toInt_ofInt m hm
  have hmag := positive_mag p 0
  have hb := (mag radix2 (F2R (Float radix2 p.toInt 0))).mag_bound
    (F2R_neq_0 radix2 _ (ne_of_gt p.toInt_pos))
  rw [hmag, add_zero, ← digits2_positive, hp] at hb
  simpa only [F2R, bpow, zpow_zero, mul_one, abs_of_pos (by exact_mod_cast hm : (0 : Real) < m)]
    using hb

private theorem digits2_eq_bounds (m d : Int) (hm : 0 < m)
    (h : bpow radix2 (d - 1) ≤ (m : Real) ∧ (m : Real) < bpow radix2 d) :
    Zdigits2 m = d := by
  have hb := digits2_bounds m hm
  have h1 := lt_bpow radix2 _ _ (lt_of_le_of_lt hb.1 h.2)
  have h2 := lt_bpow radix2 _ _ (lt_of_le_of_lt h.1 hb.2)
  omega

theorem shl_align_correct' (mx : positive) (ex e : Int) (he : e ≤ ex) :
    let (mx', ex') := shl_align mx ex e
    F2R (Float radix2 mx'.toInt e) = F2R (Float radix2 mx.toInt ex) ∧ ex' = e := by
  by_cases h : e < ex
  · simp only [shl_align, h, ↓reduceIte]
    refine ⟨?_, True.intro⟩
    have hn : ((ex - e).toNat : Int) = ex - e := Int.toNat_of_nonneg (by omega)
    have hp : ((2 ^ (ex - e).toNat : Nat) : Real) = bpow radix2 (ex - e) := by
      rw [← hn]
      simp only [bpow, radix2, Int.cast_ofNat, zpow_natCast, Nat.cast_pow, Nat.cast_ofNat,
        Int.toNat_natCast]
    simp only [F2R, positive.toInt, positive.toNat_shiftLeft, Nat.cast_mul, Int.cast_mul,
      Int.cast_natCast]
    rw [hp, mul_assoc, ← bpow_plus, sub_add_cancel]
  · have heq : ex = e := by omega
    subst e
    simp only [shl_align, lt_self_iff_false, ↓reduceIte, and_self]

theorem shl_align_correct (mx : positive) (ex ex' : Int) :
    let (mx', ex'') := shl_align mx ex ex'
    F2R (Float radix2 mx.toInt ex) = F2R (Float radix2 mx'.toInt ex'') ∧ ex'' ≤ ex' := by
  by_cases h : ex' ≤ ex
  · have hh := shl_align_correct' mx ex ex' h
    change F2R (Float radix2 (shl_align mx ex ex').1.toInt ex') =
      F2R (Float radix2 mx.toInt ex) ∧ (shl_align mx ex ex').2 = ex' at hh
    change F2R (Float radix2 mx.toInt ex) =
      F2R (Float radix2 (shl_align mx ex ex').1.toInt (shl_align mx ex ex').2) ∧
      (shl_align mx ex ex').2 ≤ ex'
    rw [hh.2]
    exact ⟨hh.1.symm, le_refl _⟩
  · simp only [shl_align, not_lt.mpr (le_of_lt (lt_of_not_ge h)), ↓reduceIte]
    exact ⟨True.intro, le_of_lt (lt_of_not_ge h)⟩

theorem snd_shl_align (mx : positive) (ex ex' : Int) (he : ex' ≤ ex) :
    (shl_align mx ex ex').2 = ex' := by
  by_cases h : ex' < ex
  · simp only [shl_align, h, ↓reduceIte]
  · simp only [shl_align, h, ↓reduceIte]; omega

theorem shl_align_fexp_correct (mx : positive) (ex : Int) :
    let (mx', ex') := shl_align_fexp prec emax mx ex
    F2R (Float radix2 mx.toInt ex) = F2R (Float radix2 mx'.toInt ex') ∧
      ex' ≤ fexp prec emax (Zdigits radix2 mx'.toInt + ex') := by
  have h := shl_align_correct mx ex (fexp prec emax ((digits2_pos mx).toInt + ex))
  change F2R (Float radix2 mx.toInt ex) =
      F2R (Float radix2 (shl_align_fexp prec emax mx ex).1.toInt
        (shl_align_fexp prec emax mx ex).2) ∧
    (shl_align_fexp prec emax mx ex).2 ≤ fexp prec emax ((digits2_pos mx).toInt + ex) at h
  change F2R (Float radix2 mx.toInt ex) =
      F2R (Float radix2 (shl_align_fexp prec emax mx ex).1.toInt
        (shl_align_fexp prec emax mx ex).2) ∧
    (shl_align_fexp prec emax mx ex).2 ≤ fexp prec emax
      (Zdigits radix2 (shl_align_fexp prec emax mx ex).1.toInt + (shl_align_fexp prec emax mx ex).2)
  refine ⟨h.1, ?_⟩
  have hm := congrArg (fun x : Real => (mag radix2 x : Int)) h.1
  dsimp only at hm
  rw [positive_mag, positive_mag] at hm
  rw [← Zpos_digits2_pos, ← hm]
  exact h.2

theorem binary_overflow_correct (prec_gt_0_ : Prec_gt_0 prec)
    (prec_lt_emax_ : Prec_lt_emax prec emax) (m : mode) (s : Bool) :
    valid_binary prec emax (binary_overflow prec emax m s) = true := by
  have hp := prec_gt_0_.prec_gt_0
  unfold binary_overflow
  split
  · rfl
  · rw [if_pos (by omega : 0 ≤ prec)]
    let k : Int := 2 ^ prec.toNat - 1
    have hprec : (prec.toNat : Int) = prec := Int.toNat_of_nonneg (by omega)
    have hpNat : 0 < prec.toNat := by omega
    have htwo : (1 : Int) < 2 ^ prec.toNat := one_lt_pow₀ (by decide) (by omega)
    have hk : 0 < k := by dsimp only [k]; omega
    have hpow : bpow radix2 prec = (2 ^ prec.toNat : Int) := by
      rw [← hprec]
      simp only [bpow, radix2, Int.cast_ofNat, zpow_natCast, Int.cast_pow, Int.toNat_natCast]
    have hd : Zdigits2 k = prec := by
      apply digits2_eq_bounds k prec hk
      have hhalf : (2 : Int) ^ (prec.toNat - 1) ≤ k := by
        have hn : prec.toNat = (prec.toNat - 1) + 1 := by omega
        have hpos : 0 < (2 : Int) ^ (prec.toNat - 1) := pow_pos (by decide) _
        dsimp only [k]
        conv_rhs => rw [hn, pow_succ]
        omega
      have hpow' : bpow radix2 (prec - 1) = ((2 : Int) ^ (prec.toNat - 1) : Int) := by
        rw [show prec - 1 = ((prec.toNat - 1 : Nat) : Int) by omega]
        simp only [bpow, radix2, Int.cast_ofNat, zpow_natCast, Int.cast_pow]
      rw [hpow', hpow]
      constructor
      · exact_mod_cast hhalf
      · exact_mod_cast (show k < 2 ^ prec.toNat by dsimp only [k]; omega)
    have hd' : (digits2_pos (positive.ofInt k)).toInt = prec := by
      rw [← digits2_positive, positive.toInt_ofInt k hk, hd]
    change bounded prec emax (positive.ofInt k) (emax - prec) = true
    simp only [bounded, canonical_mantissa, hd',
      show prec + (emax - prec) = emax by omega,
      fexp_emax prec emax prec_gt_0_ prec_lt_emax_, le_refl, decide_true, Bool.and_self]

theorem inbetween_shr_1 (x : Real) (mrs : shr_record) (e : Int)
    (hm : 0 ≤ mrs.shr_m)
    (hl : inbetween_float radix2 mrs.shr_m e x (loc_of_shr_record mrs)) :
    inbetween_float radix2 (shr_1 mrs).shr_m (e + 1) x (loc_of_shr_record (shr_1 mrs)) := by
  rcases mrs with ⟨m, r, s⟩
  dsimp only at hm hl ⊢
  have hdiv : m.tdiv 2 = m / 2 := Int.tdiv_eq_ediv_of_nonneg hm
  have habs := Int.natAbs_of_nonneg hm
  have hpar : m.natAbs % 2 = 0 ∨ m.natAbs % 2 = 1 := by omega
  have hp := bpow_gt_0 radix2 e
  have hb := inbetween_float_bounds radix2 x m e (loc_of_shr_record ⟨m, r, s⟩) hl
  have he : bpow radix2 (e + 1) = 2 * bpow radix2 e := by
    rw [bpow_plus_1]; rfl
  rcases hpar with hpar | hpar
  · have hq : m = 2 * (m / 2) := by omega
    have hqr : (m : Real) = 2 * ((m / 2 : Int) : Real) := by exact_mod_cast hq
    cases r <;> cases s <;>
      simp only [shr_1, hdiv, hpar, Nat.zero_ne_one, decide_false,
        Bool.false_or, Bool.or_false, Bool.true_or, loc_of_shr_record] at hl ⊢
    · cases hl with
      | inbetween_Exact hx =>
        apply inbetween_Exact
        simp only [F2R, he] at hx ⊢
        rw [hx, hqr]; ring
    all_goals
      have hstrict := inbetween_bounds_not_Eq _ _ _ _ hl (by intro h; cases h)
      apply inbetween_Inexact
      · simp only [F2R, Int.cast_add, Int.cast_one, he] at hb hstrict ⊢
        constructor <;> nlinarith [hqr]
      · apply Rcompare_Lt
        simp only [F2R, Int.cast_add, Int.cast_one, he] at hb ⊢
        nlinarith [hqr]
  · have hq : m = 2 * (m / 2) + 1 := by omega
    have hqr : (m : Real) = 2 * ((m / 2 : Int) : Real) + 1 := by exact_mod_cast hq
    cases r <;> cases s <;>
      simp only [shr_1, hdiv, hpar, decide_true, Bool.false_or, Bool.or_false,
        Bool.true_or, loc_of_shr_record] at hl ⊢
    · cases hl with
      | inbetween_Exact hx =>
        apply inbetween_Inexact
        · simp only [F2R, Int.cast_add, Int.cast_one, he] at hx ⊢
          constructor <;> nlinarith [hqr]
        · apply Rcompare_Eq
          simp only [F2R, Int.cast_add, Int.cast_one, he] at hx ⊢
          nlinarith [hqr]
    all_goals
      have hstrict := inbetween_bounds_not_Eq _ _ _ _ hl (by intro h; cases h)
      apply inbetween_Inexact
      · simp only [F2R, Int.cast_add, Int.cast_one, he] at hb hstrict ⊢
        constructor <;> nlinarith [hqr]
      · apply Rcompare_Gt
        simp only [F2R, Int.cast_add, Int.cast_one, he] at hstrict ⊢
        nlinarith [hqr]

theorem le_shr1_le (mrs : shr_record) (hm : 0 ≤ mrs.shr_m) :
    0 ≤ (shr_1 mrs).shr_m ∧
      2 * (shr_1 mrs).shr_m ≤ mrs.shr_m ∧ mrs.shr_m < 2 * ((shr_1 mrs).shr_m + 1) := by
  simp only [shr_1, Int.tdiv_eq_ediv_of_nonneg hm]
  omega

private theorem iter_pos_eq_iterate {α : Type u} (f : α → α) (p : positive) (x : α) :
    iter_pos f p x = f^[p.toNat] x := by
  induction p generalizing x with
  | xH => rfl
  | xO p ih =>
    simp only [iter_pos, ih, positive.toNat, two_mul, Function.iterate_add_apply]
  | xI p ih =>
    simp only [iter_pos, ih, positive.toNat, two_mul, Function.iterate_add_apply,
      Function.iterate_one]

private theorem shr_nonneg (mrs : shr_record) (e n : Int) (hm : 0 ≤ mrs.shr_m) :
    0 ≤ (shr mrs e n).1.shr_m := by
  unfold shr
  split
  · rw [iter_pos_eq_iterate]
    generalize (positive.ofInt n).toNat = k
    induction k with
    | zero => exact hm
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (le_shr1_le _ ih).1
  · exact hm

theorem inbetween_shr (x : Real) (m e : Int) (l : location) (n : Int)
    (hm : 0 ≤ m) (hl : inbetween_float radix2 m e x l) :
    let (mrs, e') := shr (shr_record_of_loc m l) e n
    inbetween_float radix2 mrs.shr_m e' x (loc_of_shr_record mrs) := by
  by_cases hn : 0 < n
  · simp only [shr, hn, ↓reduceIte, iter_pos_eq_iterate]
    have hnat : ((positive.ofInt n).toNat : Int) = n := positive.toInt_ofInt n hn
    rw [show e + n = e + ((positive.ofInt n).toNat : Int) by omega]
    generalize (positive.ofInt n).toNat = k
    have hbase : inbetween_float radix2 (shr_record_of_loc m l).shr_m e x
        (loc_of_shr_record (shr_record_of_loc m l)) := by
      rwa [shr_m_shr_record_of_loc, loc_of_shr_record_of_loc]
    have hmbase : 0 ≤ (shr_record_of_loc m l).shr_m := by rwa [shr_m_shr_record_of_loc]
    have hh : ∀ k, 0 ≤ (shr_1^[k] (shr_record_of_loc m l)).shr_m ∧
        inbetween_float radix2 (shr_1^[k] (shr_record_of_loc m l)).shr_m (e + k) x
          (loc_of_shr_record (shr_1^[k] (shr_record_of_loc m l))) := by
      intro k
      induction k with
      | zero => simpa only [Function.iterate_zero_apply, Nat.cast_zero, add_zero] using ⟨hmbase, hbase⟩
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        refine ⟨(le_shr1_le _ ih.1).1, ?_⟩
        simpa only [Nat.cast_succ, add_assoc] using inbetween_shr_1 x _ (e + k) ih.1 ih.2
    exact (hh k).2
  · simpa only [shr, hn, ↓reduceIte, shr_m_shr_record_of_loc, loc_of_shr_record_of_loc] using hl

private theorem bpow_int_nat (e : Int) (he : 0 ≤ e) :
    bpow radix2 e = ((2 : Int) ^ e.toNat : Int) := by
  conv_lhs => rw [← Int.toNat_of_nonneg he]
  simp only [bpow, radix2, Int.cast_ofNat, zpow_natCast, Int.cast_pow]

private theorem digits2_gt0 (m : Int) (hm : 0 < m) : 0 < Zdigits2 m := by
  have h := (digits2_pos (positive.ofInt m)).toInt_pos
  rw [← digits2_positive, positive.toInt_ofInt m hm] at h
  exact h

private theorem inbetween_positive_mag (x : Real) (m e : Int) (l : location)
    (hm : 0 < m) (hl : inbetween_float radix2 m e x l) :
    (mag radix2 x : Int) = Zdigits2 m + e := by
  have hb := inbetween_float_bounds radix2 x m e l hl
  have hd := digits2_bounds m hm
  have hdn := digits2_gt0 m hm
  have hmInt : m < (2 : Int) ^ (Zdigits2 m).toNat := by
    rw [bpow_int_nat _ hdn.le] at hd
    exact_mod_cast hd.2
  have hupper : ((m + 1 : Int) : Real) ≤ bpow radix2 (Zdigits2 m) := by
    rw [bpow_int_nat _ hdn.le]
    exact_mod_cast (show m + 1 ≤ 2 ^ (Zdigits2 m).toNat by omega)
  apply mag_unique_pos
  rw [show Zdigits2 m + e - 1 = (Zdigits2 m - 1) + e by omega,
    bpow_plus, bpow_plus]
  exact ⟨(mul_le_mul_of_nonneg_right hd.1 (bpow_ge_0 radix2 e)).trans hb.1,
    hb.2.trans_le (mul_le_mul_of_nonneg_right hupper (bpow_ge_0 radix2 e))⟩

private theorem shr_fexp_exponent (m e : Int) (l : location) :
    (shr_fexp prec emax m e l).2 = max e (fexp prec emax (Zdigits2 m + e)) := by
  unfold shr_fexp shr
  split <;> dsimp only <;> omega

private theorem first_shift_exponent (hp : 0 < prec) (x : Real) (m e : Int) (l : location)
    (hx : x ≠ 0) (hl : inbetween_float radix2 m e |x| l)
    (he : e ≤ cexp radix2 (fexp prec emax) x) :
    (shr_fexp prec emax m e l).2 = cexp radix2 (fexp prec emax) x := by
  have hb := inbetween_float_bounds radix2 |x| m e l hl
  have hm : 0 ≤ m := by
    have := gt_0_F2R radix2 (m + 1) e ((abs_nonneg x).trans_lt hb.2)
    omega
  rw [shr_fexp_exponent]
  by_cases hm0 : m = 0
  · subst m
    have hb' : |x| < bpow radix2 e := by simpa only [zero_add, F2R_bpow] using hb.2
    have hmag := (mag radix2 x).mag_bound hx
    have hme : (mag radix2 x : Int) ≤ e := by
      have := lt_bpow radix2 _ _ (hmag.1.trans_lt hb')
      omega
    change e ≤ max ((mag radix2 x : Int) - prec) (emin prec emax) at he
    change max e (fexp prec emax (Zdigits2 0 + e)) = _
    simp only [Zdigits2, ↓reduceIte, zero_add]
    unfold cexp fexp
    omega
  · have hmag := inbetween_positive_mag |x| m e l (by omega) hl
    rw [mag_abs] at hmag
    have hc : cexp radix2 (fexp prec emax) x = fexp prec emax (Zdigits2 m + e) := by
      unfold cexp; rw [hmag]
    rw [← hc]
    exact max_eq_right he

private theorem first_shift_mantissa_bounds (hp : 0 < prec) (x : Real) (m : Int) (l : location)
    (hx : x ≠ 0)
    (hl : inbetween_float radix2 m (cexp radix2 (fexp prec emax) x) |x| l) :
    0 ≤ m ∧ m < (2 : Int) ^ prec.toNat ∧
      (emin prec emax < cexp radix2 (fexp prec emax) x →
        (2 : Int) ^ (prec - 1).toNat ≤ m) := by
  let e := cexp radix2 (fexp prec emax) x
  have hb := inbetween_float_bounds radix2 |x| m e l hl
  have hmag := (mag radix2 x).mag_bound hx
  have he : (mag radix2 x : Int) ≤ prec + e := by dsimp [e, cexp, fexp]; omega
  have hm0 : 0 ≤ m := by
    have := gt_0_F2R radix2 (m + 1) e ((abs_nonneg x).trans_lt hb.2)
    omega
  have hmx : (m : Real) * bpow radix2 e < bpow radix2 prec * bpow radix2 e := by
    exact hb.1.trans_lt (hmag.2.trans_le (by rw [← bpow_plus]; exact bpow_le _ _ _ he))
  have hmlt := (mul_lt_mul_iff_left₀ (bpow_gt_0 radix2 e)).mp hmx
  rw [bpow_int_nat prec hp.le] at hmlt
  refine ⟨hm0, by exact_mod_cast hmlt, ?_⟩
  intro hnormal
  have hex : (mag radix2 x : Int) - prec = e := by
    dsimp [e, cexp, fexp] at hnormal ⊢; omega
  have hlower : bpow radix2 (prec - 1) < ((m + 1 : Int) : Real) := by
    apply (mul_lt_mul_iff_left₀ (bpow_gt_0 radix2 e)).mp
    rw [← bpow_plus, show prec - 1 + e = (mag radix2 x : Int) - 1 by omega]
    exact hmag.1.trans_lt hb.2
  rw [bpow_int_nat (prec - 1) (by omega)] at hlower
  have hlower' : (2 : Int) ^ (prec - 1).toNat < m + 1 := by exact_mod_cast hlower
  omega

private theorem second_shift_exact (hp : 0 < prec) (m e : Int)
    (he : emin prec emax ≤ e) (hm : 0 ≤ m) (hupper : m ≤ (2 : Int) ^ prec.toNat)
    (hcanonical : m ≠ 0 → e ≤ fexp prec emax (Zdigits2 m + e)) :
    let r := shr_fexp prec emax m e loc_Exact
    F2R (Float radix2 r.1.shr_m r.2) = F2R (Float radix2 m e) ∧
      0 ≤ r.1.shr_m ∧
      (r.1.shr_m ≠ 0 → fexp prec emax (Zdigits2 r.1.shr_m + r.2) = r.2) := by
  by_cases hm0 : m = 0
  · subst m
    have hf : fexp prec emax (Zdigits2 0 + e) - e ≤ 0 := by
      simp only [Zdigits2, ↓reduceIte, zero_add, fexp]; omega
    simp only [shr_fexp, shr, not_lt.mpr hf, ↓reduceIte, shr_record_of_loc]
    exact ⟨True.intro, le_refl _, fun h => (h rfl).elim⟩
  · have hmpos : 0 < m := by omega
    have hd := digits2_bounds m hmpos
    have hpbound : Zdigits2 m ≤ prec + 1 := by
      have hup : (m : Real) ≤ bpow radix2 prec := by
        rw [bpow_int_nat prec hp.le]; exact_mod_cast hupper
      have := le_bpow radix2 _ _ (hd.1.trans hup)
      omega
    by_cases hdprec : Zdigits2 m ≤ prec
    · have hf : fexp prec emax (Zdigits2 m + e) = e := by
        have := hcanonical hm0
        unfold fexp at *; omega
      simp only [shr_fexp, hf, sub_self, shr, lt_self_iff_false, ↓reduceIte, shr_record_of_loc]
      exact ⟨True.intro, hm, fun _ => True.intro⟩
    · have hdprec : Zdigits2 m = prec + 1 := by omega
      have hmeq : m = (2 : Int) ^ prec.toNat := by
        have hlo := hd.1
        rw [hdprec, add_sub_cancel_right, bpow_int_nat prec hp.le] at hlo
        have hlo' : (2 : Int) ^ prec.toNat ≤ m := by exact_mod_cast hlo
        omega
      have hf : fexp prec emax (Zdigits2 m + e) - e = 1 := by
        rw [hdprec]; unfold fexp; omega
      let q : Int := 2 ^ (prec - 1).toNat
      have hqpos : 0 < q := pow_pos (by decide) _
      have hmq : m = 2 * q := by
        rw [hmeq, show prec.toNat = (prec - 1).toNat + 1 by omega, pow_succ]
        exact mul_comm _ _
      have hdiv : m.tdiv 2 = q := by rw [Int.tdiv_eq_ediv_of_nonneg hm]; omega
      have hqd : Zdigits2 q = prec := by
        apply digits2_eq_bounds q prec hqpos
        rw [bpow_int_nat (prec - 1) (by omega), bpow_int_nat prec hp.le]
        refine ⟨le_refl _, ?_⟩
        have hlt : q < (2 : Int) ^ prec.toNat := by rw [← hmeq, hmq]; omega
        exact_mod_cast hlt
      have hqcanon : fexp prec emax (Zdigits2 q + (e + 1)) = e + 1 := by
        rw [hqd]; unfold fexp; omega
      simp only [shr_fexp, hf, shr, show (0 : Int) < 1 by decide, ↓reduceIte]
      simp only [show positive.ofInt 1 = positive.xH from rfl, iter_pos,
        shr_1, shr_record_of_loc, hdiv]
      refine ⟨?_, hqpos.le, fun _ => hqcanon⟩
      have hmqR : (m : Real) = 2 * (q : Real) := by exact_mod_cast hmq
      simp only [F2R, bpow_plus_1, radix2, Int.cast_ofNat, hmqR]
      ring

theorem binary_fit_aux_correct (prec_gt_0_ : Prec_gt_0 prec)
    (prec_lt_emax_ : Prec_lt_emax prec emax) (mode : mode) (sx : Bool)
    (mx : positive) (ex : Int) (hc : canonical_mantissa prec emax mx ex = true) :
    let x := SF2R radix2 (S754_finite sx mx ex)
    let z := binary_fit_aux prec emax mode sx mx ex
    valid_binary prec emax z = true ∧
    if Rlt_bool |x| (bpow radix2 emax) then
      SF2R radix2 z = x ∧ is_finite_SF z = true ∧ sign_SF z = sx
    else z = binary_overflow prec emax mode sx := by
  dsimp only
  have habs : |SF2R radix2 (S754_finite sx mx ex)| = F2R (Float radix2 mx.toInt ex) := by
    rw [SF2R, F2R_cond_Zopp, abs_cond_Ropp, abs_of_pos (F2R_gt_0 radix2 _ mx.toInt_pos)]
  unfold binary_fit_aux
  split
  · rename_i he
    have hb : bounded prec emax mx ex = true := by
      simp only [bounded, hc, he, decide_true, Bool.and_self]
    refine ⟨hb, ?_⟩
    rw [habs, Rlt_bool_true _ _ (bounded_lt_emax prec emax mx ex hb)]
    exact ⟨rfl, rfl, rfl⟩
  · rename_i he
    refine ⟨binary_overflow_correct prec emax prec_gt_0_ prec_lt_emax_ mode sx, ?_⟩
    have hn : bpow radix2 emax ≤ F2R (Float radix2 mx.toInt ex) := by
      apply le_of_not_gt
      intro hlt
      have hb := bounded_canonical_lt_emax prec emax prec_gt_0_ prec_lt_emax_ mx ex
        (canonical_canonical_mantissa prec emax false mx ex hc) hlt
      have he' : ex ≤ emax - prec := by
        simpa only [bounded, hc, Bool.true_and, decide_eq_true_eq] using hb
      exact he he'
    rw [habs, Rlt_bool_false _ _ hn]
    rfl

theorem binary_round_aux_correct' (prec_gt_0_ : Prec_gt_0 prec)
    (prec_lt_emax_ : Prec_lt_emax prec emax) (mode : mode) (x : Real)
    (mx ex : Int) (lx : location) (hx : x ≠ 0)
    (hl : inbetween_float radix2 mx ex |x| lx)
    (he : ex ≤ cexp radix2 (fexp prec emax) x) :
    let z := binary_round_aux prec emax mode (Rlt_bool x 0) mx ex lx
    valid_binary prec emax z = true ∧
    if Rlt_bool |round radix2 (fexp prec emax) (round_mode mode) x| (bpow radix2 emax) then
      SF2R radix2 z = round radix2 (fexp prec emax) (round_mode mode) x ∧
      is_finite_SF z = true ∧ sign_SF z = Rlt_bool x 0
    else z = binary_overflow prec emax mode (Rlt_bool x 0) := by
  have hp := prec_gt_0_.prec_gt_0
  let r1 := shr_fexp prec emax mx ex lx
  let n := choice_mode mode (Rlt_bool x 0) r1.1.shr_m (loc_of_shr_record r1.1)
  let r2 := shr_fexp prec emax n r1.2 loc_Exact
  have hm : 0 ≤ mx := by
    have hb := inbetween_float_bounds radix2 |x| mx ex lx hl
    have := gt_0_F2R radix2 (mx + 1) ex ((abs_nonneg x).trans_lt hb.2)
    omega
  have h1 : inbetween_float radix2 r1.1.shr_m r1.2 |x| (loc_of_shr_record r1.1) :=
    inbetween_shr |x| mx ex lx _ hm hl
  have he1 : r1.2 = cexp radix2 (fexp prec emax) x :=
    first_shift_exponent prec emax hp x mx ex lx hx hl he
  have h1' := h1
  rw [he1] at h1'
  have hb := first_shift_mantissa_bounds prec emax hp x _ _ hx h1'
  have hn := le_choice_mode_le mode (Rlt_bool x 0) r1.1.shr_m (loc_of_shr_record r1.1)
  change r1.1.shr_m ≤ n ∧ n ≤ r1.1.shr_m + 1 at hn
  have hn0 : 0 ≤ n := hb.1.trans hn.1
  have hnupper : n ≤ (2 : Int) ^ prec.toNat := by omega
  have hemin : emin prec emax ≤ r1.2 := by
    rw [he1]; change emin prec emax ≤ max _ _; exact le_max_right _ _
  have hncanonical : n ≠ 0 → r1.2 ≤ fexp prec emax (Zdigits2 n + r1.2) := by
    intro hnzero
    by_cases hnnormal : emin prec emax < r1.2
    · have hlow := hb.2.2 (by rwa [he1] at hnnormal)
      have hdn := (digits2_bounds n (by omega)).2
      have hlown : bpow radix2 (prec - 1) ≤ (n : Real) := by
        rw [bpow_int_nat (prec - 1) (by omega)]
        exact_mod_cast hlow.trans hn.1
      have hd : prec ≤ Zdigits2 n := by
        have := lt_bpow radix2 _ _ (hlown.trans_lt hdn)
        omega
      unfold fexp; omega
    · unfold fexp; omega
  have h2 := second_shift_exact prec emax hp n r1.2 hemin hn0 hnupper hncanonical
  change F2R (Float radix2 r2.1.shr_m r2.2) = F2R (Float radix2 n r1.2) ∧
    0 ≤ r2.1.shr_m ∧
      (r2.1.shr_m ≠ 0 → fexp prec emax (Zdigits2 r2.1.shr_m + r2.2) = r2.2) at h2
  have hy : round radix2 (fexp prec emax) (round_mode mode) x =
      F2R (Float radix2 (cond_Zopp (Rlt_bool x 0) n) r1.2) := by
    rw [he1]
    exact inbetween_float_round_sign radix2 (fexp prec emax) (round_mode mode)
      (choice_mode mode) (round_mode_choice_mode mode) x _ _ h1'
  have hyabs : |round radix2 (fexp prec emax) (round_mode mode) x| =
      F2R (Float radix2 r2.1.shr_m r2.2) := by
    rw [hy, F2R_cond_Zopp, abs_cond_Ropp, abs_of_nonneg (F2R_ge_0 radix2 _ hn0), h2.1]
  have hz : binary_round_aux prec emax mode (Rlt_bool x 0) mx ex lx =
      if r2.1.shr_m = 0 then S754_zero (Rlt_bool x 0)
      else if 0 < r2.1.shr_m then
        binary_fit_aux prec emax mode (Rlt_bool x 0) (positive.ofInt r2.1.shr_m) r2.2
      else S754_nan := rfl
  dsimp only
  rw [hz]
  by_cases hm2 : r2.1.shr_m = 0
  · rw [if_pos hm2]
    have hy0 : round radix2 (fexp prec emax) (round_mode mode) x = 0 := by
      apply abs_eq_zero.mp
      rw [hyabs, hm2, F2R_0]
    rw [hy0, abs_zero, Rlt_bool_true _ _ (bpow_gt_0 radix2 emax)]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · have hm2pos : 0 < r2.1.shr_m := by have := h2.2.1; omega
    rw [if_neg hm2, if_pos hm2pos]
    have hcast := positive.toInt_ofInt r2.1.shr_m hm2pos
    have hc : canonical_mantissa prec emax (positive.ofInt r2.1.shr_m) r2.2 = true := by
      apply decide_eq_true
      rw [← digits2_positive, hcast]
      exact h2.2.2 hm2
    have hf := binary_fit_aux_correct prec emax prec_gt_0_ prec_lt_emax_ mode
      (Rlt_bool x 0) (positive.ofInt r2.1.shr_m) r2.2 hc
    dsimp only at hf
    have hyfit : SF2R radix2 (S754_finite (Rlt_bool x 0) (positive.ofInt r2.1.shr_m) r2.2) =
        round radix2 (fexp prec emax) (round_mode mode) x := by
      rw [SF2R, hcast, F2R_cond_Zopp, h2.1, hy, F2R_cond_Zopp]
    rw [hyfit] at hf
    exact hf

theorem binary_round_aux_correct (prec_gt_0_ : Prec_gt_0 prec)
    (prec_lt_emax_ : Prec_lt_emax prec emax) (mode : mode) (x : Real)
    (mx : positive) (ex : Int) (lx : location)
    (hl : inbetween_float radix2 mx.toInt ex |x| lx)
    (he : ex ≤ fexp prec emax (Zdigits radix2 mx.toInt + ex)) :
    let z := binary_round_aux prec emax mode (Rlt_bool x 0) mx.toInt ex lx
    valid_binary prec emax z = true ∧
    if Rlt_bool |round radix2 (fexp prec emax) (round_mode mode) x| (bpow radix2 emax) then
      SF2R radix2 z = round radix2 (fexp prec emax) (round_mode mode) x ∧
      is_finite_SF z = true ∧ sign_SF z = Rlt_bool x 0
    else z = binary_overflow prec emax mode (Rlt_bool x 0) := by
  have hb := inbetween_float_bounds radix2 |x| mx.toInt ex lx hl
  have hx : x ≠ 0 := abs_pos.mp ((F2R_gt_0 radix2 _ mx.toInt_pos).trans_le hb.1)
  have hmag := inbetween_positive_mag |x| mx.toInt ex lx mx.toInt_pos hl
  rw [mag_abs, Zdigits2_Zdigits] at hmag
  apply binary_round_aux_correct' prec emax prec_gt_0_ prec_lt_emax_ mode x mx.toInt ex lx hx hl
  unfold cexp
  rw [hmag]
  exact he

theorem binary_round_correct (prec_gt_0_ : Prec_gt_0 prec)
    (prec_lt_emax_ : Prec_lt_emax prec emax) (m : mode) (sx : Bool) (mx : positive) (ex : Int) :
    let z := binary_round prec emax m sx mx ex
    valid_binary prec emax z = true ∧
    let x := F2R (Float radix2 (cond_Zopp sx mx.toInt) ex)
    if Rlt_bool |round radix2 (fexp prec emax) (round_mode m) x| (bpow radix2 emax) then
      SF2R radix2 z = round radix2 (fexp prec emax) (round_mode m) x ∧
      is_finite_SF z = true ∧ sign_SF z = sx
    else z = binary_overflow prec emax m sx := by
  let p := shl_align_fexp prec emax mx ex
  let x := F2R (Float radix2 (cond_Zopp sx mx.toInt) ex)
  have hp := shl_align_fexp_correct prec emax mx ex
  change F2R (Float radix2 mx.toInt ex) = F2R (Float radix2 p.1.toInt p.2) ∧
    p.2 ≤ fexp prec emax (Zdigits radix2 p.1.toInt + p.2) at hp
  have hxsign : Rlt_bool x 0 = sx := by
    dsimp only [x]
    rw [F2R_cond_Zopp]
    exact Rlt_bool_cond_Ropp _ sx (F2R_gt_0 radix2 _ mx.toInt_pos)
  have hl : inbetween_float radix2 p.1.toInt p.2 |x| loc_Exact := by
    apply inbetween_Exact
    dsimp only [x]
    rw [F2R_cond_Zopp, abs_cond_Ropp, abs_of_pos (F2R_gt_0 radix2 _ mx.toInt_pos), hp.1]
  have h := binary_round_aux_correct prec emax prec_gt_0_ prec_lt_emax_ m x p.1 p.2 loc_Exact hl hp.2
  rw [hxsign] at h
  exact h

theorem is_nan_binary_round (prec_gt_0_ : Prec_gt_0 prec)
    (prec_lt_emax_ : Prec_lt_emax prec emax) (mode : mode) (sx : Bool) (mx : positive) (ex : Int) :
    is_nan_SF (binary_round prec emax mode sx mx ex) = false := by
  have h := (binary_round_correct prec emax prec_gt_0_ prec_lt_emax_ mode sx mx ex).2
  dsimp only at h
  split at h
  · have hf := h.2.1
    generalize binary_round prec emax mode sx mx ex = z at hf ⊢
    cases z <;> first | rfl | cases hf
  · rw [h]
    exact is_nan_binary_overflow prec emax mode sx

def binary_normalize (prec_gt_0_ : Prec_gt_0 prec) (prec_lt_emax_ : Prec_lt_emax prec emax)
    (mode : mode) (m e : Int) (szero : Bool) : binary_float prec emax :=
  match m with
  | .ofNat 0 => B754_zero szero
  | .ofNat (n + 1) =>
      SF2B (binary_round prec emax mode false (positive.ofNat (n + 1)) e)
        (binary_round_correct prec emax prec_gt_0_ prec_lt_emax_ mode false
          (positive.ofNat (n + 1)) e).1
  | .negSucc n =>
      SF2B (binary_round prec emax mode true (positive.ofNat (n + 1)) e)
        (binary_round_correct prec emax prec_gt_0_ prec_lt_emax_ mode true
          (positive.ofNat (n + 1)) e).1

private theorem round_mode_zero (mode : mode) : round_mode mode 0 = 0 := by
  have h := round_mode_choice_mode mode 0 0 loc_Exact
    (inbetween_Exact _ _ _ (by simp only [abs_zero, Int.cast_zero]))
  rw [Rlt_bool_false 0 0 (le_refl _)] at h
  cases mode <;> simpa only [choice_mode, round_sign_DN, round_sign_UP, round_N,
    cond_incr, cond_Zopp, Bool.false_eq_true, ↓reduceIte] using h

private theorem round_zero (mode : mode) :
    round radix2 (fexp prec emax) (round_mode mode) 0 = 0 := by
  unfold Flocq.Core.Generic_fmt.round scaled_mantissa
  rw [zero_mul, round_mode_zero, F2R_0]

private theorem normalize_finite_correct (prec_gt_0_ : Prec_gt_0 prec)
    (prec_lt_emax_ : Prec_lt_emax prec emax) (m : mode) (s : Bool)
    (p : positive) (ex : Int) (szero : Bool) :
    let x := F2R (Float radix2 (cond_Zopp s p.toInt) ex)
    let z := SF2B (binary_round prec emax m s p ex)
      (binary_round_correct prec emax prec_gt_0_ prec_lt_emax_ m s p ex).1
    if Rlt_bool |round radix2 (fexp prec emax) (round_mode m) x| (bpow radix2 emax) then
      B2R z = round radix2 (fexp prec emax) (round_mode m) x ∧
      is_finite z = true ∧
      Bsign z = (match Rcompare x 0 with | .eq => szero | .lt => true | .gt => false)
    else B2SF z = binary_overflow prec emax m (Rlt_bool x 0) := by
  let x := F2R (Float radix2 (cond_Zopp s p.toInt) ex)
  have hs : Rlt_bool x 0 = s := by
    dsimp only [x]; rw [F2R_cond_Zopp]
    exact Rlt_bool_cond_Ropp _ _ (F2R_gt_0 radix2 _ p.toInt_pos)
  have hc : Rcompare x 0 = if s then .lt else .gt := by
    have hp := F2R_gt_0 radix2 (Float radix2 p.toInt ex) p.toInt_pos
    dsimp only [x]
    rw [F2R_cond_Zopp]
    cases s
    · exact Rcompare_Gt _ _ hp
    · exact Rcompare_Lt _ _ (neg_neg_of_pos hp)
  have h := (binary_round_correct prec emax prec_gt_0_ prec_lt_emax_ m s p ex).2
  dsimp only at h ⊢
  change (if Rlt_bool |round radix2 (fexp prec emax) (round_mode m) x| (bpow radix2 emax) then _ else _) at h ⊢
  by_cases htest : Rlt_bool |round radix2 (fexp prec emax) (round_mode m) x| (bpow radix2 emax) = true
  · simp only [htest, ↓reduceIte] at h ⊢
    rw [B2R_SF2B, is_finite_SF2B, Bsign_SF2B, hc]
    refine ⟨h.1, h.2.1, ?_⟩
    rw [h.2.2]
    cases s <;> rfl
  · simp only [htest] at h ⊢
    rw [B2SF_SF2B, hs]
    exact h

theorem binary_normalize_correct (prec_gt_0_ : Prec_gt_0 prec)
    (prec_lt_emax_ : Prec_lt_emax prec emax) (m : mode) (mx ex : Int) (szero : Bool) :
    let x := F2R (Float radix2 mx ex)
    let z := binary_normalize prec emax prec_gt_0_ prec_lt_emax_ m mx ex szero
    if Rlt_bool |round radix2 (fexp prec emax) (round_mode m) x| (bpow radix2 emax) then
      B2R z = round radix2 (fexp prec emax) (round_mode m) x ∧
      is_finite z = true ∧
      Bsign z = (match Rcompare x 0 with | .eq => szero | .lt => true | .gt => false)
    else B2SF z = binary_overflow prec emax m (Rlt_bool x 0) := by
  cases mx with
  | ofNat n =>
    cases n with
    | zero =>
      simp only [show Int.ofNat 0 = 0 from rfl, binary_normalize, F2R_0, round_zero, abs_zero,
        Rlt_bool_true _ _ (bpow_gt_0 radix2 emax), ↓reduceIte, B2R, is_finite, Bsign,
        Rcompare_Eq 0 0 rfl, and_self]
    | succ n =>
      have hp : (positive.ofNat (n + 1)).toInt = ((n + 1 : Nat) : Int) := by
        simp only [positive.toInt, positive.toNat_ofNat, max_eq_left (by omega : 1 ≤ n + 1)]
      have h := normalize_finite_correct prec emax prec_gt_0_ prec_lt_emax_ m false
        (positive.ofNat (n + 1)) ex szero
      simpa only [binary_normalize, cond_Zopp, Bool.false_eq_true, ↓reduceIte, hp] using h
  | negSucc n =>
    have hp : (positive.ofNat (n + 1)).toInt = ((n + 1 : Nat) : Int) := by
      simp only [positive.toInt, positive.toNat_ofNat, max_eq_left (by omega : 1 ≤ n + 1)]
    have h := normalize_finite_correct prec emax prec_gt_0_ prec_lt_emax_ m true
      (positive.ofNat (n + 1)) ex szero
    simpa only [binary_normalize, cond_Zopp, ↓reduceIte, hp, Int.negSucc_eq] using h

theorem is_nan_binary_normalize (prec_gt_0_ : Prec_gt_0 prec)
    (prec_lt_emax_ : Prec_lt_emax prec emax) (mode : mode) (m e : Int) (szero : Bool) :
    is_nan (binary_normalize prec emax prec_gt_0_ prec_lt_emax_ mode m e szero) = false := by
  have h := binary_normalize_correct prec emax prec_gt_0_ prec_lt_emax_ mode m e szero
  dsimp only at h
  split at h
  · have hf := h.2.1
    generalize binary_normalize prec emax prec_gt_0_ prec_lt_emax_ mode m e szero = z at hf ⊢
    cases z <;> first | rfl | cases hf
  · rw [← is_nan_SF_B2SF, h]
    exact is_nan_binary_overflow prec emax mode _

private theorem round_aux_zero (mode : mode) (s : Bool) (e : Int) :
    binary_round_aux prec emax mode s 0 e loc_Exact = S754_zero s := by
  have hi (p : positive) : iter_pos shr_1 p ⟨0, false, false⟩ = ⟨0, false, false⟩ := by
    induction p with
    | xH => rfl
    | xO p ih => simp only [iter_pos, ih]
    | xI p ih =>
      change iter_pos shr_1 p (iter_pos shr_1 p ⟨0, false, false⟩) = _
      rw [ih, ih]
  have hs (e' : Int) : (shr_fexp prec emax 0 e' loc_Exact).1 = ⟨0, false, false⟩ := by
    unfold shr_fexp shr shr_record_of_loc
    split <;> dsimp only
    · exact hi _
  unfold binary_round_aux
  dsimp only
  rw [hs]
  have hc : choice_mode mode s 0 (loc_of_shr_record ⟨0, false, false⟩) = 0 := by
    cases mode <;> cases s <;> rfl
  rw [hc, hs]
  rfl

private theorem round_aux_valid (hp : Prec_gt_0 prec) (he : Prec_lt_emax prec emax)
    (mode : mode) (s : Bool) (m e : Int) (l : location) (hm : 0 ≤ m)
    (hc : e ≤ fexp prec emax (Zdigits2 m + e)) :
    valid_binary prec emax (binary_round_aux prec emax mode s m e l) = true := by
  by_cases hz : m = 0 ∧ l = loc_Exact
  · rcases hz with ⟨rfl, rfl⟩
    rw [round_aux_zero]
    rfl
  obtain ⟨y, hy⟩ := inbetween_float_ex radix2 m e l
  have hb := inbetween_float_bounds radix2 y m e l hy
  have hypos : 0 < y := by
    by_cases hm0 : m = 0
    · subst m
      have hl : l ≠ loc_Exact := fun hl => hz ⟨rfl, hl⟩
      have hh := inbetween_bounds_not_Eq _ _ _ _ hy hl
      simpa only [F2R_0] using hh.1
    · exact (F2R_gt_0 radix2 _ (show 0 < m by omega)).trans_le hb.1
  have hx : cond_Ropp s y ≠ 0 := by
    cases s <;> simp only [cond_Ropp, Bool.false_eq_true, ↓reduceIte, ne_eq, neg_eq_zero]
      <;> exact ne_of_gt hypos
  have habs : |cond_Ropp s y| = y := by rw [abs_cond_Ropp, abs_of_pos hypos]
  have hce : e ≤ cexp radix2 (fexp prec emax) (cond_Ropp s y) := by
    by_cases hm0 : m = 0
    · have hp0 := hp.prec_gt_0
      have hemin : e ≤ emin prec emax := by
        simp only [hm0, Zdigits2, ↓reduceIte, zero_add, fexp] at hc
        omega
      exact hemin.trans (le_max_right _ _)
    · have hmag := inbetween_positive_mag y m e l (by omega) hy
      change e ≤ fexp prec emax (mag radix2 (cond_Ropp s y) : Int)
      rw [← mag_abs radix2 (cond_Ropp s y), habs, hmag]
      exact hc
  have h := (binary_round_aux_correct' prec emax hp he mode (cond_Ropp s y) m e l
    hx (by rwa [habs]) hce).1
  rwa [Rlt_bool_cond_Ropp y s hypos] at h

private theorem positive_mul_toInt (x y : positive) :
    (x.mul y).toInt = x.toInt * y.toInt := by
  have h := Nat.mul_pos x.toNat_pos y.toNat_pos
  simp only [positive.mul, positive.toInt, positive.toNat_ofNat, max_eq_left (by omega :
    1 ≤ x.toNat * y.toNat), Nat.cast_mul]

private theorem digits2_mono_pos (m n : Int) (hm : 0 < m) (hmn : m ≤ n) :
    Zdigits2 m ≤ Zdigits2 n := by
  have hb1 := (digits2_bounds m hm).1
  have hb2 := (digits2_bounds n (hm.trans_le hmn)).2
  have hmnR : (m : Real) ≤ n := by exact_mod_cast hmn
  have hh := lt_bpow radix2 _ _ (hb1.trans_lt (hmnR.trans_lt hb2))
  omega

private theorem mult_round_valid (hp : Prec_gt_0 prec) (he : Prec_lt_emax prec emax)
    (mode : mode) (s : Bool) (mx : positive) (ex : Int) (hx : bounded prec emax mx ex = true)
    (my : positive) (ey : Int) (hy : bounded prec emax my ey = true) :
    valid_binary prec emax (binary_round_aux prec emax mode s (mx.mul my).toInt
      (ex + ey) loc_Exact) = true := by
  have hx' : fexp prec emax (Zdigits2 mx.toInt + ex) = ex := by
    rw [digits2_positive]
    have hh : canonical_mantissa prec emax mx ex = true ∧ decide (ex ≤ emax - prec) = true := by
      simpa only [bounded, Bool.and_eq_true] using hx
    exact of_decide_eq_true hh.1
  have hy' : fexp prec emax (Zdigits2 my.toInt + ey) = ey := by
    rw [digits2_positive]
    have hh : canonical_mantissa prec emax my ey = true ∧ decide (ey ≤ emax - prec) = true := by
      simpa only [bounded, Bool.and_eq_true] using hy
    exact of_decide_eq_true hh.1
  have hmx := mx.toInt_pos
  have hmy := my.toInt_pos
  have hxle : mx.toInt ≤ (mx.mul my).toInt := by rw [positive_mul_toInt]; nlinarith
  have hyle : my.toInt ≤ (mx.mul my).toInt := by rw [positive_mul_toInt]; nlinarith
  have hdx := digits2_mono_pos mx.toInt _ hmx hxle
  have hdy := digits2_mono_pos my.toInt _ hmy hyle
  apply round_aux_valid prec emax hp he mode s _ _ _ (mx.mul my).toInt_pos.le
  have hp0 := hp.prec_gt_0
  have hpe := he.prec_lt_emax
  unfold fexp emin at *
  omega

def Bmult {prec emax : Int} {hp : Prec_gt_0 prec} {he : Prec_lt_emax prec emax}
    (m : mode) (x y : binary_float prec emax) : binary_float prec emax :=
  match x, y with
  | B754_nan, _ | _, B754_nan => B754_nan
  | B754_infinity sx, B754_infinity sy
  | B754_infinity sx, B754_finite sy _ _ _
  | B754_finite sx _ _ _, B754_infinity sy => B754_infinity (xor sx sy)
  | B754_infinity _, B754_zero _ | B754_zero _, B754_infinity _ => B754_nan
  | B754_finite sx _ _ _, B754_zero sy
  | B754_zero sx, B754_finite sy _ _ _
  | B754_zero sx, B754_zero sy => B754_zero (xor sx sy)
  | B754_finite sx mx ex hx, B754_finite sy my ey hy =>
      SF2B _ (mult_round_valid prec emax hp he m (xor sx sy) mx ex hx my ey hy)

private theorem div_round_valid (hp : Prec_gt_0 prec) (he : Prec_lt_emax prec emax)
    (mode : mode) (s : Bool) (mx : positive) (ex : Int) (my : positive) (ey : Int) :
    let r := SFdiv_core_binary prec emax mx.toInt ex my.toInt ey
    valid_binary prec emax (binary_round_aux prec emax mode s r.1.1 r.1.2 r.2) = true := by
  let dx := Zdigits2 mx.toInt
  let dy := Zdigits2 my.toInt
  let e := min (fexp prec emax (dx + ex - (dy + ey))) (ex - ey)
  let shift := ex - ey - e
  have hs : 0 ≤ shift := by dsimp [shift, e]; omega
  let n := mx.toInt * (2 : Int) ^ shift.toNat
  have hn : 0 < n := mul_pos mx.toInt_pos (pow_pos (by decide) _)
  have hnum : (if 0 < shift then mx.toInt * 2 ^ shift.toNat
      else if shift = 0 then mx.toInt else 0) = n := by
    by_cases h : 0 < shift
    · simp only [h, ↓reduceIte]; rfl
    · have hz : shift = 0 := by omega
      simp only [hz, lt_self_iff_false, ↓reduceIte, n, Int.toNat_zero, pow_zero, mul_one]
  change valid_binary prec emax (binary_round_aux prec emax mode s
    ((if 0 < shift then mx.toInt * 2 ^ shift.toNat else if shift = 0 then mx.toInt else 0).fdiv my.toInt)
    e (new_location my.toInt
      ((if 0 < shift then mx.toInt * 2 ^ shift.toNat else if shift = 0 then mx.toInt else 0).fmod my.toInt))) = true
  rw [hnum, Int.fdiv_eq_ediv_of_nonneg _ my.toInt_pos.le]
  apply round_aux_valid prec emax hp he mode s _ _ _ (Int.ediv_nonneg hn.le my.toInt_pos.le)
  by_cases hemin : e ≤ emin prec emax
  · exact hemin.trans (le_max_right _ _)
  · have hp0 := hp.prec_gt_0
    have heq : e ≤ dx + ex - (dy + ey) - prec := by
      have hh : e ≤ max (dx + ex - (dy + ey) - prec) (emin prec emax) := min_le_left _ _
      omega
    have hshift : dy + (prec - 1) ≤ dx - 1 + shift := by dsimp [shift]; omega
    have hnbound : bpow radix2 (dx - 1 + shift) ≤ (n : Real) := by
      rw [bpow_plus]
      have hdx := (digits2_bounds mx.toInt mx.toInt_pos).1
      have h := mul_le_mul_of_nonneg_right hdx (bpow_ge_0 radix2 shift)
      simpa only [n, Int.cast_mul, bpow_int_nat shift hs] using h
    have hmybound : (my.toInt : Real) * bpow radix2 (prec - 1) <
        bpow radix2 (dy + (prec - 1)) := by
      rw [bpow_plus]
      exact mul_lt_mul_of_pos_right (digits2_bounds my.toInt my.toInt_pos).2
        (bpow_gt_0 radix2 _)
    have hnbound := (bpow_le radix2 _ _ hshift).trans hnbound
    have hprod : my.toInt * (2 : Int) ^ (prec - 1).toNat < n := by
      have hh := hmybound.trans_le hnbound
      rw [bpow_int_nat (prec - 1) (by omega)] at hh
      exact_mod_cast hh
    have hr := Int.emod_lt_of_pos n my.toInt_pos
    have hmod := Int.mul_ediv_add_emod n my.toInt
    have hquot : (2 : Int) ^ (prec - 1).toNat ≤ n / my.toInt := by
      have hm := my.toInt_pos
      nlinarith
    have hqpos : 0 < n / my.toInt := (pow_pos (by decide) _).trans_le hquot
    have hqhi := (digits2_bounds (n / my.toInt) hqpos).2
    have hqlo : bpow radix2 (prec - 1) ≤ ((n / my.toInt : Int) : Real) := by
      rw [bpow_int_nat (prec - 1) (by omega)]
      exact_mod_cast hquot
    have hd := lt_bpow radix2 _ _ (hqlo.trans_lt hqhi)
    unfold fexp
    omega

def Bdiv {prec emax : Int} {hp : Prec_gt_0 prec} {he : Prec_lt_emax prec emax}
    (m : mode) (x y : binary_float prec emax) : binary_float prec emax :=
  match x, y with
  | B754_nan, _ | _, B754_nan => B754_nan
  | B754_infinity _, B754_infinity _ => B754_nan
  | B754_infinity sx, B754_finite sy _ _ _
  | B754_infinity sx, B754_zero sy
  | B754_finite sx _ _ _, B754_zero sy => B754_infinity (xor sx sy)
  | B754_finite sx _ _ _, B754_infinity sy
  | B754_zero sx, B754_infinity sy
  | B754_zero sx, B754_finite sy _ _ _ => B754_zero (xor sx sy)
  | B754_zero _, B754_zero _ => B754_nan
  | B754_finite sx mx ex _, B754_finite sy my ey _ =>
      SF2B _ (div_round_valid prec emax hp he m (xor sx sy) mx ex my ey)

def Fplus_naive (sx : Bool) (mx : positive) (ex : Int)
    (sy : Bool) (my : positive) (ey ez : Int) : Int :=
  cond_Zopp sx (shl_align mx ex ez).1.toInt + cond_Zopp sy (shl_align my ey ez).1.toInt

def Bplus {prec emax : Int} {hp : Prec_gt_0 prec} {he : Prec_lt_emax prec emax}
    (m : mode) (x y : binary_float prec emax) : binary_float prec emax :=
  match x, y with
  | B754_nan, _ | _, B754_nan => B754_nan
  | B754_infinity sx, B754_infinity sy => if sx == sy then x else B754_nan
  | B754_infinity _, _ => x
  | _, B754_infinity _ => y
  | B754_zero sx, B754_zero sy =>
      if sx == sy then x else B754_zero (match m with | mode_DN => true | _ => false)
  | B754_zero _, _ => y
  | _, B754_zero _ => x
  | B754_finite sx mx ex _, B754_finite sy my ey _ =>
      let ez := min ex ey
      binary_normalize prec emax hp he m (Fplus_naive sx mx ex sy my ey ez) ez
        (match m with | mode_DN => true | _ => false)

def Bminus {prec emax : Int} {hp : Prec_gt_0 prec} {he : Prec_lt_emax prec emax}
    (m : mode) (x y : binary_float prec emax) : binary_float prec emax :=
  match x, y with
  | B754_nan, _ | _, B754_nan => B754_nan
  | B754_infinity sx, B754_infinity sy => if sx == !sy then x else B754_nan
  | B754_infinity _, _ => x
  | _, B754_infinity sy => B754_infinity (!sy)
  | B754_zero sx, B754_zero sy =>
      if sx == !sy then x else B754_zero (match m with | mode_DN => true | _ => false)
  | B754_zero _, B754_finite sy my ey hy => B754_finite (!sy) my ey hy
  | _, B754_zero _ => x
  | B754_finite sx mx ex _, B754_finite sy my ey _ =>
      let ez := min ex ey
      binary_normalize prec emax hp he m (Fplus_naive sx mx ex (!sy) my ey ez) ez
        (match m with | mode_DN => true | _ => false)

end Flocq.IEEE754.BinarySingleNaN

namespace Flocq.IEEE754
export BinarySingleNaN
  (mode mode_NE mode_ZR mode_DN mode_UP mode_NA Prec_lt_emax
    Build_Prec_lt_emax round_mode)
end Flocq.IEEE754
