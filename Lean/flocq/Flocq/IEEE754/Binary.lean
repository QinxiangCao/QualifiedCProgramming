import Flocq.IEEE754.BinarySingleNaN

namespace Flocq.IEEE754.Binary

open Flocq.Core.FLX Flocq.Core.Raux
open Flocq.IEEE754.BinarySingleNaN hiding binary_float B754_zero B754_infinity B754_nan B754_finite
open Flocq.IEEE754

/-!
Source-shaped payload-carrying binary floats and bridges from
`flocq/src/IEEE754/Binary.v`.
-/

open Coq.Numbers.BinNums Coq.Floats.SpecFloat Flocq.Core.Zaux Flocq.Core.Defs

inductive full_float : Type where
  | F754_zero (s : Bool)
  | F754_infinity (s : Bool)
  | F754_nan (s : Bool) (m : positive)
  | F754_finite (s : Bool) (m : positive) (e : Int)
  deriving DecidableEq, Repr

export full_float (F754_zero F754_infinity F754_nan F754_finite)

def FF2SF : full_float → spec_float
  | F754_zero s => S754_zero s
  | F754_infinity s => S754_infinity s
  | F754_nan _ _ => S754_nan
  | F754_finite s m e => S754_finite s m e

noncomputable def FF2R (beta : radix) : full_float → Real
  | F754_finite s m e => F2R (Float beta (cond_Zopp s m.toInt) e)
  | _ => 0

theorem SF2R_FF2SF (beta : radix) (x : full_float) :
    SF2R beta (FF2SF x) = FF2R beta x := by cases x <;> rfl

def SF2FF : spec_float → full_float
  | S754_zero s => F754_zero s
  | S754_infinity s => F754_infinity s
  | S754_nan => F754_nan false .xH
  | S754_finite s m e => F754_finite s m e

theorem FF2SF_SF2FF (x : spec_float) : FF2SF (SF2FF x) = x := by cases x <;> rfl

theorem FF2R_SF2FF (beta : radix) (x : spec_float) :
    FF2R beta (SF2FF x) = SF2R beta x := by cases x <;> rfl

def is_nan_FF : full_float → Bool
  | F754_nan _ _ => true
  | _ => false

theorem is_nan_SF2FF (x : spec_float) : is_nan_FF (SF2FF x) = is_nan_SF x := by
  cases x <;> rfl

theorem is_nan_FF2SF (x : full_float) : is_nan_SF (FF2SF x) = is_nan_FF x := by
  cases x <;> rfl

theorem SF2FF_FF2SF (x : full_float) (h : is_nan_FF x = false) : SF2FF (FF2SF x) = x := by
  cases x <;> first | rfl | contradiction

def sign_FF : full_float → Bool
  | F754_nan s _ | F754_zero s | F754_infinity s | F754_finite s _ _ => s

def is_finite_FF : full_float → Bool
  | F754_finite _ _ _ | F754_zero _ => true
  | _ => false

theorem is_finite_SF2FF (x : spec_float) : is_finite_FF (SF2FF x) = is_finite_SF x := by
  cases x <;> rfl

theorem sign_SF2FF (x : spec_float) : sign_FF (SF2FF x) = sign_SF x := by cases x <;> rfl

def nan_pl (prec : Int) (pl : positive) : Bool := decide ((digits2_pos pl).toInt < prec)

def valid_binary (prec emax : Int) : full_float → Bool
  | F754_finite _ m e => bounded prec emax m e
  | F754_nan _ pl => nan_pl prec pl
  | _ => true

theorem valid_binary_SF2FF (prec emax : Int) (x : spec_float)
    (h : is_nan_SF x = false) :
    valid_binary prec emax (SF2FF x) = Coq.Floats.SpecFloat.valid_binary prec emax x := by
  cases x <;> first | rfl | contradiction

inductive binary_float (prec emax : Int) : Type where
  | B754_zero (s : Bool)
  | B754_infinity (s : Bool)
  | B754_nan (s : Bool) (pl : positive) (h : nan_pl prec pl = true)
  | B754_finite (s : Bool) (m : positive) (e : Int) (h : bounded prec emax m e = true)
  deriving DecidableEq, Repr

export binary_float (B754_zero B754_infinity B754_nan B754_finite)

variable (prec emax : Int)

def B2BSN : binary_float prec emax → BinarySingleNaN.binary_float prec emax
  | B754_zero s => .B754_zero s
  | B754_infinity s => .B754_infinity s
  | B754_nan _ _ _ => .B754_nan
  | B754_finite s m e h => .B754_finite s m e h

def FF2B : (x : full_float) → valid_binary prec emax x = true → binary_float prec emax
  | F754_zero s, _ => B754_zero s
  | F754_infinity s, _ => B754_infinity s
  | F754_nan s p, h => B754_nan s p h
  | F754_finite s m e, h => B754_finite s m e h

def B2FF : binary_float prec emax → full_float
  | B754_zero s => F754_zero s
  | B754_infinity s => F754_infinity s
  | B754_nan s p _ => F754_nan s p
  | B754_finite s m e _ => F754_finite s m e

noncomputable def B2R : binary_float prec emax → Real
  | B754_finite s m e _ => F2R (Float radix2 (cond_Zopp s m.toInt) e)
  | _ => 0

def B2SF : binary_float prec emax → spec_float
  | B754_zero s => S754_zero s
  | B754_infinity s => S754_infinity s
  | B754_nan _ _ _ => S754_nan
  | B754_finite s m e _ => S754_finite s m e

theorem B2SF_B2BSN (x : binary_float prec emax) :
    BinarySingleNaN.B2SF (B2BSN prec emax x) = B2SF prec emax x := by cases x <;> rfl
theorem B2SF_FF2B (x : full_float) (hx : valid_binary prec emax x = true) :
    B2SF prec emax (FF2B prec emax x hx) = FF2SF x := by cases x <;> rfl
theorem B2R_B2BSN (x : binary_float prec emax) :
    BinarySingleNaN.B2R (B2BSN prec emax x) = B2R prec emax x := by cases x <;> rfl

theorem generic_format_B2R (x : binary_float prec emax) :
    Flocq.Core.Generic_fmt.generic_format radix2 (fexp prec emax) (B2R prec emax x) := by
  rw [← B2R_B2BSN]
  exact BinarySingleNaN.generic_format_B2R prec emax _

theorem abs_B2R_lt_emax (x : binary_float prec emax) :
    |B2R prec emax x| < bpow radix2 emax := by
  rw [← B2R_B2BSN]
  exact BinarySingleNaN.abs_B2R_lt_emax prec emax _

theorem FF2SF_B2FF (x : binary_float prec emax) :
    FF2SF (B2FF prec emax x) = B2SF prec emax x := by cases x <;> rfl
theorem FF2R_B2FF (x : binary_float prec emax) :
    FF2R radix2 (B2FF prec emax x) = B2R prec emax x := by cases x <;> rfl
theorem B2FF_FF2B (x : full_float) (hx : valid_binary prec emax x = true) :
    B2FF prec emax (FF2B prec emax x hx) = x := by cases x <;> rfl
theorem valid_binary_B2FF (x : binary_float prec emax) :
    valid_binary prec emax (B2FF prec emax x) = true := by
  cases x <;> first | rfl | assumption
theorem FF2B_B2FF (x : binary_float prec emax)
    (h : valid_binary prec emax (B2FF prec emax x) = true) :
    FF2B prec emax (B2FF prec emax x) h = x := by cases x <;> rfl
theorem FF2B_B2FF_valid (x : binary_float prec emax) :
    FF2B prec emax (B2FF prec emax x) (valid_binary_B2FF prec emax x) = x :=
  FF2B_B2FF prec emax x _
theorem B2R_FF2B (x : full_float) (hx : valid_binary prec emax x = true) :
    B2R prec emax (FF2B prec emax x hx) = FF2R radix2 x := by cases x <;> rfl
theorem match_FF2B {T : Sort u} (fz fi : Bool → T) (fn : Bool → positive → T)
    (ff : Bool → positive → Int → T) (x : full_float) (hx : valid_binary prec emax x = true) :
    (match FF2B prec emax x hx with
      | B754_zero s => fz s | B754_infinity s => fi s
      | B754_nan s p _ => fn s p | B754_finite s m e _ => ff s m e) =
    (match x with
      | F754_zero s => fz s | F754_infinity s => fi s
      | F754_nan s p => fn s p | F754_finite s m e => ff s m e) := by cases x <;> rfl
theorem B2FF_inj (x y : binary_float prec emax)
    (h : B2FF prec emax x = B2FF prec emax y) : x = y := by
  rw [← FF2B_B2FF_valid prec emax x, ← FF2B_B2FF_valid prec emax y]
  congr 1

def is_finite_strict : binary_float prec emax → Bool
  | B754_finite _ _ _ _ => true | _ => false
def Bsign : binary_float prec emax → Bool
  | B754_zero s | B754_infinity s | B754_nan s _ _ | B754_finite s _ _ _ => s
def is_finite : binary_float prec emax → Bool
  | B754_zero _ | B754_finite _ _ _ _ => true | _ => false
def is_nan : binary_float prec emax → Bool
  | B754_nan _ _ _ => true | _ => false

theorem is_finite_strict_B2BSN (x : binary_float prec emax) :
    BinarySingleNaN.is_finite_strict (B2BSN prec emax x) = is_finite_strict prec emax x := by
  cases x <;> rfl
theorem Bsign_FF2B (x : full_float) (hx : valid_binary prec emax x = true) :
    Bsign prec emax (FF2B prec emax x hx) = sign_FF x := by cases x <;> rfl
theorem is_finite_B2BSN (x : binary_float prec emax) :
    BinarySingleNaN.is_finite (B2BSN prec emax x) = is_finite prec emax x := by cases x <;> rfl
theorem is_finite_FF2B (x : full_float) (hx : valid_binary prec emax x = true) :
    is_finite prec emax (FF2B prec emax x hx) = is_finite_FF x := by cases x <;> rfl
theorem is_finite_B2FF (x : binary_float prec emax) :
    is_finite_FF (B2FF prec emax x) = is_finite prec emax x := by cases x <;> rfl
theorem is_nan_B2BSN (x : binary_float prec emax) :
    BinarySingleNaN.is_nan (B2BSN prec emax x) = is_nan prec emax x := by cases x <;> rfl
theorem is_nan_FF2B (x : full_float) (hx : valid_binary prec emax x = true) :
    is_nan prec emax (FF2B prec emax x hx) = is_nan_FF x := by cases x <;> rfl
theorem is_nan_B2FF (x : binary_float prec emax) :
    is_nan_FF (B2FF prec emax x) = is_nan prec emax x := by cases x <;> rfl

def get_nan_pl : binary_float prec emax → positive
  | B754_nan _ p _ => p | _ => .xH
def build_nan (x : {x : binary_float prec emax // is_nan prec emax x = true}) :
    binary_float prec emax :=
  B754_nan (Bsign prec emax x.1) (get_nan_pl prec emax x.1) (by
    obtain ⟨x, hx⟩ := x
    cases x <;> first | assumption | contradiction)
theorem build_nan_correct (x : {x : binary_float prec emax // is_nan prec emax x = true}) :
    build_nan prec emax x = x.1 := by
  obtain ⟨x, hx⟩ := x
  cases x <;> first | rfl | contradiction
theorem B2R_build_nan (x : {x : binary_float prec emax // is_nan prec emax x = true}) :
    B2R prec emax (build_nan prec emax x) = 0 := rfl
theorem is_finite_build_nan (x : {x : binary_float prec emax // is_nan prec emax x = true}) :
    is_finite prec emax (build_nan prec emax x) = false := rfl
theorem is_nan_build_nan (x : {x : binary_float prec emax // is_nan prec emax x = true}) :
    is_nan prec emax (build_nan prec emax x) = true := rfl

def BSN2B (nan : {x : binary_float prec emax // is_nan prec emax x = true}) :
    BinarySingleNaN.binary_float prec emax → binary_float prec emax
  | .B754_zero s => B754_zero s
  | .B754_infinity s => B754_infinity s
  | .B754_nan => build_nan prec emax nan
  | .B754_finite s m e h => B754_finite s m e h
theorem B2BSN_BSN2B (nan : {x : binary_float prec emax // is_nan prec emax x = true})
    (x : BinarySingleNaN.binary_float prec emax) :
    B2BSN prec emax (BSN2B prec emax nan x) = x := by cases x <;> rfl
theorem B2R_BSN2B (nan : {x : binary_float prec emax // is_nan prec emax x = true})
    (x : BinarySingleNaN.binary_float prec emax) :
    B2R prec emax (BSN2B prec emax nan x) = BinarySingleNaN.B2R x := by cases x <;> rfl
theorem is_finite_BSN2B (nan : {x : binary_float prec emax // is_nan prec emax x = true})
    (x : BinarySingleNaN.binary_float prec emax) :
    is_finite prec emax (BSN2B prec emax nan x) = BinarySingleNaN.is_finite x := by cases x <;> rfl
theorem is_nan_BSN2B (nan : {x : binary_float prec emax // is_nan prec emax x = true})
    (x : BinarySingleNaN.binary_float prec emax) :
    is_nan prec emax (BSN2B prec emax nan x) = BinarySingleNaN.is_nan x := by cases x <;> rfl
theorem Bsign_B2BSN (x : binary_float prec emax) (h : is_nan prec emax x = false) :
    BinarySingleNaN.Bsign (B2BSN prec emax x) = Bsign prec emax x := by
  cases x <;> first | rfl | contradiction
theorem Bsign_BSN2B (nan : {x : binary_float prec emax // is_nan prec emax x = true})
    (x : BinarySingleNaN.binary_float prec emax) (h : BinarySingleNaN.is_nan x = false) :
    Bsign prec emax (BSN2B prec emax nan x) = BinarySingleNaN.Bsign x := by
  cases x <;> first | rfl | contradiction

def BSN2B' : (x : BinarySingleNaN.binary_float prec emax) →
    BinarySingleNaN.is_nan x = false → binary_float prec emax
  | .B754_zero s, _ => B754_zero s
  | .B754_infinity s, _ => B754_infinity s
  | .B754_nan, h => False.elim (Bool.noConfusion h)
  | .B754_finite s m e h, _ => B754_finite s m e h
theorem B2BSN_BSN2B' (x : BinarySingleNaN.binary_float prec emax)
    (hx : BinarySingleNaN.is_nan x = false) :
    B2BSN prec emax (BSN2B' prec emax x hx) = x := by
  cases x <;> first | rfl | contradiction
theorem B2R_BSN2B' (x : BinarySingleNaN.binary_float prec emax)
    (hx : BinarySingleNaN.is_nan x = false) :
    B2R prec emax (BSN2B' prec emax x hx) = BinarySingleNaN.B2R x := by
  cases x <;> first | rfl | contradiction
theorem B2FF_BSN2B' (x : BinarySingleNaN.binary_float prec emax)
    (hx : BinarySingleNaN.is_nan x = false) :
    B2FF prec emax (BSN2B' prec emax x hx) = SF2FF (BinarySingleNaN.B2SF x) := by
  cases x <;> first | rfl | contradiction
theorem Bsign_BSN2B' (x : BinarySingleNaN.binary_float prec emax)
    (hx : BinarySingleNaN.is_nan x = false) :
    Bsign prec emax (BSN2B' prec emax x hx) = BinarySingleNaN.Bsign x := by
  cases x <;> first | rfl | contradiction
theorem is_finite_BSN2B' (x : BinarySingleNaN.binary_float prec emax)
    (hx : BinarySingleNaN.is_nan x = false) :
    is_finite prec emax (BSN2B' prec emax x hx) = BinarySingleNaN.is_finite x := by
  cases x <;> first | rfl | contradiction
theorem is_nan_BSN2B' (x : BinarySingleNaN.binary_float prec emax)
    (hx : BinarySingleNaN.is_nan x = false) :
    is_nan prec emax (BSN2B' prec emax x hx) = false := by
  cases x <;> first | rfl | contradiction

def erase : binary_float prec emax → binary_float prec emax
  | B754_zero s => B754_zero s | B754_infinity s => B754_infinity s
  | B754_nan s p h => B754_nan s p h | B754_finite s m e h => B754_finite s m e h
theorem erase_correct (x : binary_float prec emax) : erase prec emax x = x := by cases x <;> rfl

def Bopp (opp_nan : binary_float prec emax →
    {x : binary_float prec emax // is_nan prec emax x = true})
    (x : binary_float prec emax) : binary_float prec emax :=
  match x with
  | B754_nan _ _ _ => build_nan prec emax (opp_nan x)
  | B754_zero s => B754_zero (!s) | B754_infinity s => B754_infinity (!s)
  | B754_finite s m e h => B754_finite (!s) m e h

def Bcompare (x y : binary_float prec emax) : Option Ordering :=
  BinarySingleNaN.Bcompare (B2BSN prec emax x) (B2BSN prec emax y)

theorem Bopp_involutive (opp_nan : binary_float prec emax →
    {x : binary_float prec emax // is_nan prec emax x = true})
    (x : binary_float prec emax) (hx : is_nan prec emax x = false) :
    Bopp prec emax opp_nan (Bopp prec emax opp_nan x) = x := by
  cases x <;> first | contradiction | simp only [Bopp, Bool.not_not]

theorem B2R_Bopp (opp_nan : binary_float prec emax →
    {x : binary_float prec emax // is_nan prec emax x = true})
    (x : binary_float prec emax) :
    B2R prec emax (Bopp prec emax opp_nan x) = -B2R prec emax x := by
  cases x with
  | B754_zero | B754_infinity | B754_nan => exact (neg_zero : -(0 : Real) = 0).symm
  | B754_finite s m e h =>
      cases s <;> simp only [Bopp, B2R, Bool.not_false, Bool.not_true,
        cond_Zopp, Bool.false_eq_true, ↓reduceIte, F2R, Int.cast_neg, neg_mul, neg_neg]

theorem is_finite_Bopp (opp_nan : binary_float prec emax →
    {x : binary_float prec emax // is_nan prec emax x = true})
    (x : binary_float prec emax) :
    is_finite prec emax (Bopp prec emax opp_nan x) = is_finite prec emax x := by cases x <;> rfl

theorem Bsign_Bopp (opp_nan : binary_float prec emax →
    {x : binary_float prec emax // is_nan prec emax x = true})
    (x : binary_float prec emax) (hx : is_nan prec emax x = false) :
    Bsign prec emax (Bopp prec emax opp_nan x) = !Bsign prec emax x := by
  cases x <;> first | rfl | contradiction

def binary_overflow (m : mode) (s : Bool) : full_float :=
  SF2FF (BinarySingleNaN.binary_overflow prec emax m s)
def binary_round_aux (m : mode) (sx : Bool) (mx ex : Int) (lx : location) : full_float :=
  SF2FF (BinarySingleNaN.binary_round_aux prec emax m sx mx ex lx)
def shl_align_fexp (mx : positive) (ex : Int) : positive × Int :=
  shl_align mx ex (fexp prec emax ((digits2_pos mx).toInt + ex))
def binary_round (m : mode) (sx : Bool) (mx : positive) (ex : Int) : full_float :=
  SF2FF (BinarySingleNaN.binary_round prec emax m sx mx ex)

theorem shl_align_fexp_correct (mx : positive) (ex : Int) :
    let (mx', ex') := shl_align_fexp prec emax mx ex
    F2R (Float radix2 mx.toInt ex) = F2R (Float radix2 mx'.toInt ex') ∧
      ex' ≤ fexp prec emax (Flocq.Core.Digits.Zdigits radix2 mx'.toInt + ex') :=
  BinarySingleNaN.shl_align_fexp_correct prec emax mx ex

open Flocq.Core.Generic_fmt

theorem binary_round_correct (hp : Prec_gt_0 prec) (he : Prec_lt_emax prec emax)
    (m : mode) (sx : Bool) (mx : positive) (ex : Int) :
    let z := binary_round prec emax m sx mx ex
    valid_binary prec emax z = true ∧
    let x := F2R (Float radix2 (cond_Zopp sx mx.toInt) ex)
    if Rlt_bool |round radix2 (fexp prec emax) (round_mode m) x| (bpow radix2 emax) then
      FF2R radix2 z = round radix2 (fexp prec emax) (round_mode m) x ∧
        is_finite_FF z = true ∧ sign_FF z = sx
    else z = binary_overflow prec emax m sx := by
  have h := BinarySingleNaN.binary_round_correct prec emax hp he m sx mx ex
  dsimp only at h ⊢
  refine ⟨?_, ?_⟩
  · rw [binary_round, valid_binary_SF2FF prec emax _
      (BinarySingleNaN.is_nan_binary_round prec emax hp he m sx mx ex)]
    exact h.1
  · unfold binary_round binary_overflow
    rw [FF2R_SF2FF, is_finite_SF2FF, sign_SF2FF]
    split
    · rename_i hc
      simpa only [hc, ↓reduceIte] using h.2
    · rename_i hc
      have hh := h.2
      simp only [hc] at hh
      exact congrArg SF2FF hh

def binary_normalize (hp : Prec_gt_0 prec) (he : Prec_lt_emax prec emax)
    (m : mode) (mx ex : Int) (szero : Bool) : binary_float prec emax :=
  BSN2B' prec emax (BinarySingleNaN.binary_normalize prec emax hp he m mx ex szero)
    (BinarySingleNaN.is_nan_binary_normalize prec emax hp he m mx ex szero)

open Flocq.Core.Generic_fmt

theorem binary_normalize_correct (hp : Prec_gt_0 prec) (he : Prec_lt_emax prec emax)
    (m : mode) (mx ex : Int) (szero : Bool) :
    if Rlt_bool |round radix2 (fexp prec emax) (round_mode m) (F2R (Float radix2 mx ex))|
        (bpow radix2 emax) then
      B2R prec emax (binary_normalize prec emax hp he m mx ex szero) =
        round radix2 (fexp prec emax) (round_mode m) (F2R (Float radix2 mx ex)) ∧
      is_finite prec emax (binary_normalize prec emax hp he m mx ex szero) = true ∧
      Bsign prec emax (binary_normalize prec emax hp he m mx ex szero) =
        match Rcompare (F2R (Float radix2 mx ex)) 0 with
        | .eq => szero | .lt => true | .gt => false
    else B2FF prec emax (binary_normalize prec emax hp he m mx ex szero) =
      binary_overflow prec emax m (Rlt_bool (F2R (Float radix2 mx ex)) 0) := by
  have h := BinarySingleNaN.binary_normalize_correct prec emax hp he m mx ex szero
  dsimp only at h
  unfold binary_normalize
  rw [B2R_BSN2B', is_finite_BSN2B', Bsign_BSN2B', B2FF_BSN2B']
  split
  · rename_i hc
    simpa only [hc, ↓reduceIte] using h
  · rename_i hc
    simp only [hc] at h
    exact congrArg SF2FF h

def Bplus (hp : Prec_gt_0 prec) (he : Prec_lt_emax prec emax)
    (plus_nan : binary_float prec emax → binary_float prec emax →
      {x : binary_float prec emax // is_nan prec emax x = true})
    (m : mode) (x y : binary_float prec emax) : binary_float prec emax :=
  BSN2B prec emax (plus_nan x y)
    (@BinarySingleNaN.Bplus prec emax hp he m (B2BSN prec emax x) (B2BSN prec emax y))

def Bminus (hp : Prec_gt_0 prec) (he : Prec_lt_emax prec emax)
    (minus_nan : binary_float prec emax → binary_float prec emax →
      {x : binary_float prec emax // is_nan prec emax x = true})
    (m : mode) (x y : binary_float prec emax) : binary_float prec emax :=
  BSN2B prec emax (minus_nan x y)
    (@BinarySingleNaN.Bminus prec emax hp he m (B2BSN prec emax x) (B2BSN prec emax y))

def Bmult (hp : Prec_gt_0 prec) (he : Prec_lt_emax prec emax)
    (mult_nan : binary_float prec emax → binary_float prec emax →
      {x : binary_float prec emax // is_nan prec emax x = true})
    (m : mode) (x y : binary_float prec emax) : binary_float prec emax :=
  BSN2B prec emax (mult_nan x y)
    (@BinarySingleNaN.Bmult prec emax hp he m (B2BSN prec emax x) (B2BSN prec emax y))

def Bdiv (hp : Prec_gt_0 prec) (he : Prec_lt_emax prec emax)
    (div_nan : binary_float prec emax → binary_float prec emax →
      {x : binary_float prec emax // is_nan prec emax x = true})
    (m : mode) (x y : binary_float prec emax) : binary_float prec emax :=
  BSN2B prec emax (div_nan x y)
    (@BinarySingleNaN.Bdiv prec emax hp he m (B2BSN prec emax x) (B2BSN prec emax y))

end Flocq.IEEE754.Binary

namespace Flocq.IEEE754
export Binary
  (binary_float nan_pl is_finite is_nan B2R Bcompare Bopp binary_normalize Bplus Bminus Bmult Bdiv)
end Flocq.IEEE754
