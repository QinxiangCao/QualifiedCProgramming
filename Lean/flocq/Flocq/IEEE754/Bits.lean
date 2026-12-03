import Flocq.IEEE754.Binary

/-! Source encoding and decoding from `flocq/src/IEEE754/Bits.v`. -/
namespace Flocq.IEEE754.Bits

open Coq.Numbers.BinNums Coq.Floats.SpecFloat
open Flocq.Core.Digits
open Flocq.IEEE754.Binary

-- Coq's integer power is zero at negative exponents. Its signed shift
-- uses arithmetic right shift for negative shift counts.
private abbrev pow2 (e : Int) : Int := if e < 0 then 0 else 2 ^ e.toNat
private def shiftl (x n : Int) : Int :=
  if n < 0 then x / 2 ^ (-n).toNat else x * 2 ^ n.toNat

private theorem pow2_pos {e : Int} (he : 0 ≤ e) : 0 < pow2 e := by
  simp only [pow2, not_lt.mpr he, ↓reduceIte]
  positivity

private theorem pow2_nonneg (e : Int) : 0 ≤ pow2 e := by
  unfold pow2
  split <;> positivity

private theorem exp_nonneg {e x : Int} (hx : 0 ≤ x ∧ x < pow2 e) : 0 ≤ e := by
  by_contra h
  simp only [pow2, lt_of_not_ge h, ↓reduceIte] at hx
  omega

private theorem pow2_add {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    pow2 (a + b) = pow2 a * pow2 b := by
  simp only [pow2, not_lt.mpr ha, not_lt.mpr hb, not_lt.mpr (add_nonneg ha hb),
    ↓reduceIte, Int.toNat_add ha hb, pow_add]

private theorem pow2_succ {a : Int} (ha : 0 ≤ a) : pow2 (a + 1) = 2 * pow2 a := by
  rw [pow2_add ha (by omega)]
  change pow2 a * 2 = 2 * pow2 a
  ring

def join_bits (mw ew : Int) (s : Bool) (m e : Int) : Int :=
  shiftl ((if s then pow2 ew else 0) + e) mw + m

private theorem join_bits_eq (mw ew : Int) (hmw : 0 ≤ mw) (s : Bool) (m e : Int) :
    join_bits mw ew s m e = ((if s then pow2 ew else 0) + e) * pow2 mw + m := by
  simp only [join_bits, shiftl, pow2, not_lt.mpr hmw, ↓reduceIte]

theorem join_bits_range (mw ew : Int) (s : Bool) (m e : Int)
    (hm : 0 ≤ m ∧ m < pow2 mw) (he : 0 ≤ e ∧ e < pow2 ew) :
    0 ≤ join_bits mw ew s m e ∧ join_bits mw ew s m e < pow2 (mw + ew + 1) := by
  have hmw := exp_nonneg hm
  have hew := exp_nonneg he
  rw [join_bits_eq mw ew hmw, pow2_succ (add_nonneg hmw hew), pow2_add hmw hew]
  have hp := pow2_pos hmw
  cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, zero_add] <;>
    constructor <;> nlinarith

def split_bits (mw ew x : Int) : (Bool × Int) × Int :=
  let mm := pow2 mw
  let em := pow2 ew
  ((decide (mm * em ≤ x), x % mm), (x / mm) % em)

theorem split_join_bits (mw ew : Int) (s : Bool) (m e : Int)
    (hm : 0 ≤ m ∧ m < pow2 mw) (he : 0 ≤ e ∧ e < pow2 ew) :
    split_bits mw ew (join_bits mw ew s m e) = ((s, m), e) := by
  have hmw := exp_nonneg hm
  have hew := exp_nonneg he
  have hp := pow2_pos hmw
  have hq := pow2_pos hew
  rw [join_bits_eq mw ew hmw]
  have hd (a : Int) : (a * pow2 mw + m) / pow2 mw = a := by
    rw [Int.add_ediv_of_dvd_left (dvd_mul_left _ _), Int.mul_ediv_cancel _ (ne_of_gt hp),
      Int.ediv_eq_zero_of_lt hm.1 hm.2, add_zero]
  have hr (a : Int) : (a * pow2 mw + m) % pow2 mw = m := by
    rw [Int.add_emod, Int.mul_emod_left, zero_add, Int.emod_emod,
      Int.emod_eq_of_lt hm.1 hm.2]
  simp only [split_bits, hd, hr]
  cases s
  · have hs : ¬pow2 mw * pow2 ew ≤ e * pow2 mw + m := by nlinarith
    simp only [Bool.false_eq_true, ↓reduceIte, hs, decide_false, zero_add,
      Int.emod_eq_of_lt he.1 he.2]
  · have hs : pow2 mw * pow2 ew ≤ (pow2 ew + e) * pow2 mw + m := by nlinarith
    simp only [↓reduceIte, hs, decide_true, Int.add_emod, Int.emod_self, zero_add,
      Int.emod_eq_of_lt he.1 he.2]

theorem join_split_bits (mw ew : Int) (Hmw : 0 < mw) (Hew : 0 < ew)
    (x : Int) (hx : 0 ≤ x ∧ x < pow2 (mw + ew + 1)) :
    let ((s, m), e) := split_bits mw ew x
    join_bits mw ew s m e = x := by
  have hp := pow2_pos (le_of_lt Hmw)
  have hq := pow2_pos (le_of_lt Hew)
  have hd := Int.mul_ediv_add_emod x (pow2 mw)
  have hr0 := Int.emod_nonneg x (ne_of_gt hp)
  have hr1 := Int.emod_lt_of_pos x hp
  have hdiv0 : 0 ≤ x / pow2 mw := Int.ediv_nonneg hx.1 (le_of_lt hp)
  have hdiv1 : x / pow2 mw < 2 * pow2 ew := by
    apply Int.ediv_lt_of_lt_mul hp
    rw [pow2_succ (by omega), pow2_add (by omega) (by omega)] at hx
    nlinarith [hx.2]
  dsimp only [split_bits]
  rw [join_bits_eq mw ew (le_of_lt Hmw)]
  by_cases hs : pow2 mw * pow2 ew ≤ x
  · have hg : pow2 ew ≤ x / pow2 mw := by
      apply (Int.le_ediv_iff_mul_le hp).2
      nlinarith
    have hm : (x / pow2 mw) % pow2 ew = x / pow2 mw - pow2 ew := by
      conv_lhs => rw [show x / pow2 mw = (x / pow2 mw - pow2 ew) + pow2 ew by omega]
      rw [Int.add_emod, Int.emod_self, add_zero, Int.emod_emod,
        Int.emod_eq_of_lt (by omega) (by omega)]
    simp only [hs, decide_true, ↓reduceIte, hm]
    nlinarith
  · have hl : x / pow2 mw < pow2 ew := by
      apply Int.ediv_lt_of_lt_mul hp
      nlinarith
    simp only [hs, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add,
      Int.emod_eq_of_lt hdiv0 hl]
    nlinarith

theorem split_bits_inj (mw ew : Int) (Hmw : 0 < mw) (Hew : 0 < ew)
    (x y : Int) (hx : 0 ≤ x ∧ x < pow2 (mw + ew + 1))
    (hy : 0 ≤ y ∧ y < pow2 (mw + ew + 1))
    (h : split_bits mw ew x = split_bits mw ew y) : x = y := by
  have hx' := join_split_bits mw ew Hmw Hew x hx
  have hy' := join_split_bits mw ew Hmw Hew y hy
  rw [h] at hx'
  exact hx'.symm.trans hy'

def bits_of_binary_float (mw ew : Int)
    (x : binary_float (mw + 1) (pow2 (ew - 1))) : Int :=
  match x with
  | B754_zero s => join_bits mw ew s 0 0
  | B754_infinity s => join_bits mw ew s 0 (pow2 ew - 1)
  | B754_nan s p _ => join_bits mw ew s p.toInt (pow2 ew - 1)
  | B754_finite s m e _ =>
    let mf := m.toInt - pow2 mw
    if 0 ≤ mf then join_bits mw ew s mf (e - emin (mw + 1) (pow2 (ew - 1)) + 1)
    else join_bits mw ew s m.toInt 0

def split_bits_of_binary_float (mw ew : Int)
    (x : binary_float (mw + 1) (pow2 (ew - 1))) : (Bool × Int) × Int :=
  match x with
  | B754_zero s => ((s, 0), 0)
  | B754_infinity s => ((s, 0), pow2 ew - 1)
  | B754_nan s p _ => ((s, p.toInt), pow2 ew - 1)
  | B754_finite s m e _ =>
    let mf := m.toInt - pow2 mw
    if 0 ≤ mf then ((s, mf), e - emin (mw + 1) (pow2 (ew - 1)) + 1)
    else ((s, m.toInt), 0)

private theorem digits_le_iff (p : positive) (n : Int) (hn : 0 ≤ n) :
    (digits2_pos p).toInt ≤ n ↔ p.toInt < pow2 n := by
  have h := digits2_Pnat_correct p
  have he := (Zpos_digits2_pos p).trans (Z_of_nat_S_digits2_Pnat p).symm
  rw [he]
  simp only [pow2, not_lt.mpr hn, ↓reduceIte]
  constructor
  · intro hd
    exact lt_of_lt_of_le h.2 (pow_le_pow_right₀ (by decide) (by omega))
  · intro hp
    by_contra hd
    have : (2 : Int) ^ n.toNat ≤ 2 ^ digits2_Pnat p :=
      pow_le_pow_right₀ (by decide) (by omega)
    omega

private theorem finite_bounds (mw ew : Int) (Hmw : 0 < mw)
    (m : positive) (e : Int) (h : bounded (mw + 1) (pow2 (ew - 1)) m e = true) :
    emin (mw + 1) (pow2 (ew - 1)) ≤ e ∧
    e ≤ pow2 (ew - 1) - (mw + 1) ∧
    m.toInt < 2 * pow2 mw := by
  simp only [bounded, Bool.and_eq_true, canonical_mantissa, decide_eq_true_eq,
    fexp] at h
  have hd : (digits2_pos m).toInt ≤ mw + 1 := by omega
  have hm := (digits_le_iff m (mw + 1) (by omega)).1 hd
  rw [pow2_succ (by omega)] at hm
  exact ⟨by omega, h.2, hm⟩

private theorem exp_power (ew : Int) (Hew : 0 < ew) :
    pow2 ew = 2 * pow2 (ew - 1) := by
  have := pow2_succ (a := ew - 1) (by omega)
  simpa only [sub_add_cancel] using this

private theorem field_bounds (mw ew : Int) (Hmw : 0 < mw) (Hew : 0 < ew)
    (x : binary_float (mw + 1) (pow2 (ew - 1))) :
    0 ≤ (split_bits_of_binary_float mw ew x).1.2 ∧
    (split_bits_of_binary_float mw ew x).1.2 < pow2 mw ∧
    0 ≤ (split_bits_of_binary_float mw ew x).2 ∧
    (split_bits_of_binary_float mw ew x).2 < pow2 ew := by
  have hp := pow2_pos (le_of_lt Hmw)
  have hq := pow2_pos (le_of_lt Hew)
  cases x with
  | B754_zero s => simp only [split_bits_of_binary_float]; omega
  | B754_infinity s => simp only [split_bits_of_binary_float]; omega
  | B754_nan s p h =>
    have hd : (digits2_pos p).toInt ≤ mw := by
      simpa only [nan_pl, decide_eq_true_eq, Int.lt_add_one_iff] using h
    have hm := (digits_le_iff p mw (le_of_lt Hmw)).1 hd
    have hm0 := p.toInt_pos
    simp only [split_bits_of_binary_float]
    omega
  | B754_finite s m e h =>
    have hb := finite_bounds mw ew Hmw m e h
    have hm0 := m.toInt_pos
    have he := exp_power ew Hew
    simp only [split_bits_of_binary_float]
    split <;> simp only
    · dsimp only [emin] at hb ⊢
      omega
    · omega

private theorem bits_eq_join_fields (mw ew : Int)
    (x : binary_float (mw + 1) (pow2 (ew - 1))) :
    bits_of_binary_float mw ew x =
      join_bits mw ew (split_bits_of_binary_float mw ew x).1.1
        (split_bits_of_binary_float mw ew x).1.2
        (split_bits_of_binary_float mw ew x).2 := by
  cases x <;> simp only [bits_of_binary_float, split_bits_of_binary_float]
  split <;> rfl

theorem split_bits_of_binary_float_correct (mw ew : Int) (Hmw : 0 < mw) (Hew : 0 < ew)
    (x : binary_float (mw + 1) (pow2 (ew - 1))) :
    split_bits mw ew (bits_of_binary_float mw ew x) = split_bits_of_binary_float mw ew x := by
  rw [bits_eq_join_fields]
  have h := field_bounds mw ew Hmw Hew x
  exact split_join_bits mw ew _ _ _ ⟨h.1, h.2.1⟩ h.2.2

theorem bits_of_binary_float_range (mw ew : Int) (Hmw : 0 < mw) (Hew : 0 < ew)
    (x : binary_float (mw + 1) (pow2 (ew - 1))) :
    0 ≤ bits_of_binary_float mw ew x ∧ bits_of_binary_float mw ew x < pow2 (mw + ew + 1) := by
  rw [bits_eq_join_fields]
  have h := field_bounds mw ew Hmw Hew x
  exact join_bits_range mw ew _ _ _ ⟨h.1, h.2.1⟩ h.2.2

private abbrev decode_fields (mw ew : Int) (s : Bool) (m e : Int) : full_float :=
  if e = 0 then
    match m with
    | .ofNat 0 => F754_zero s
    | .ofNat (n + 1) => F754_finite s (positive.ofNat (n + 1)) (emin (mw + 1) (pow2 (ew - 1)))
    | .negSucc _ => F754_nan false .xH
  else if e = pow2 ew - 1 then
    match m with
    | .ofNat 0 => F754_infinity s
    | .ofNat (n + 1) => F754_nan s (positive.ofNat (n + 1))
    | .negSucc _ => F754_nan false .xH
  else
    match m + pow2 mw with
    | .ofNat (n + 1) =>
      F754_finite s (positive.ofNat (n + 1)) (e + emin (mw + 1) (pow2 (ew - 1)) - 1)
    | _ => F754_nan false .xH

def binary_float_of_bits_aux (mw ew x : Int) : full_float :=
  let ((s, m), e) := split_bits mw ew x
  decode_fields mw ew s m e

private theorem toInt_ofNat_succ (n : Nat) :
    (positive.ofNat (n + 1)).toInt = Int.ofNat (n + 1) := by
  simp only [positive.toInt, positive.toNat_ofNat, max_eq_left (by omega : 1 ≤ n + 1)]
  rfl

private theorem decode_valid (mw ew : Int) (Hmw : 0 < mw) (Hew : 0 < ew)
    (Hmax : mw + 1 < pow2 (ew - 1)) (s : Bool) (m e : Int)
    (hm : 0 ≤ m ∧ m < pow2 mw) (he : 0 ≤ e ∧ e < pow2 ew) :
    Binary.valid_binary (mw + 1) (pow2 (ew - 1)) (decode_fields mw ew s m e) = true := by
  have hp := pow2_pos (le_of_lt Hmw)
  have hq := exp_power ew Hew
  unfold decode_fields
  split
  · split
    · rfl
    · rename_i n
      have hd : (digits2_pos (positive.ofNat (n + 1))).toInt ≤ mw := by
        apply (digits_le_iff _ mw (le_of_lt Hmw)).2
        rw [toInt_ofNat_succ]
        exact hm.2
      simp only [Binary.valid_binary, bounded, Bool.and_eq_true, canonical_mantissa,
        decide_eq_true_eq, fexp, emin]
      constructor <;> omega
    · omega
  · rename_i he0
    split
    · split
      · rfl
      · rename_i n
        have hd : (digits2_pos (positive.ofNat (n + 1))).toInt ≤ mw := by
          apply (digits_le_iff _ mw (le_of_lt Hmw)).2
          rw [toInt_ofNat_succ]
          exact hm.2
        simp only [Binary.valid_binary, nan_pl, decide_eq_true_eq]
        omega
      · omega
    · rename_i hemax
      split
      · rename_i n hmn
        have hd : (digits2_pos (positive.ofNat (n + 1))).toInt = mw + 1 := by
          have hu : (digits2_pos (positive.ofNat (n + 1))).toInt ≤ mw + 1 := by
            apply (digits_le_iff _ (mw + 1) (by omega)).2
            rw [toInt_ofNat_succ, ← hmn, pow2_succ (by omega)]
            omega
          have hl : ¬(digits2_pos (positive.ofNat (n + 1))).toInt ≤ mw := by
            intro hh
            have hh' := (digits_le_iff _ mw (le_of_lt Hmw)).1 hh
            rw [toInt_ofNat_succ, ← hmn] at hh'
            omega
          omega
        simp only [Binary.valid_binary, bounded, Bool.and_eq_true, canonical_mantissa,
          decide_eq_true_eq, fexp, emin, hd]
        constructor <;> omega
      · rename_i hmn
        have hmpos : 0 < m + pow2 mw := by omega
        cases h : m + pow2 mw with
        | negSucc n => omega
        | ofNat n =>
          cases n with
          | zero => have : (Int.ofNat 0 : Int) = 0 := rfl; omega
          | succ n => exact False.elim (hmn n h)

theorem binary_float_of_bits_aux_correct (mw ew : Int) (Hmw : 0 < mw) (Hew : 0 < ew)
    (Hmax : mw + 1 < pow2 (ew - 1)) (x : Int) :
    Binary.valid_binary (mw + 1) (pow2 (ew - 1)) (binary_float_of_bits_aux mw ew x) = true := by
  have hp := pow2_pos (le_of_lt Hmw)
  have hq := pow2_pos (le_of_lt Hew)
  exact decode_valid mw ew Hmw Hew Hmax _ _ _
    ⟨Int.emod_nonneg _ (ne_of_gt hp), Int.emod_lt_of_pos _ hp⟩
    ⟨Int.emod_nonneg _ (ne_of_gt hq), Int.emod_lt_of_pos _ hq⟩

def binary_float_of_bits (mw ew : Int) (Hmw : 0 < mw) (Hew : 0 < ew)
    (Hmax : mw + 1 < pow2 (ew - 1)) (x : Int) : binary_float (mw + 1) (pow2 (ew - 1)) :=
  FF2B (mw + 1) (pow2 (ew - 1)) (binary_float_of_bits_aux mw ew x)
    (binary_float_of_bits_aux_correct mw ew Hmw Hew Hmax x)

private theorem match_positive {α : Sort u} (p : positive)
    (fz : α) (fp : positive → α) (fn : Nat → α) :
    (match p.toInt with
      | .ofNat 0 => fz
      | .ofNat (n + 1) => fp (positive.ofNat (n + 1))
      | .negSucc n => fn n) = fp p := by
  have hp := p.toNat_pos
  generalize hn : p.toNat = n
  cases n with
  | zero => omega
  | succ n =>
    simp only [positive.toInt, hn]
    rw [← hn, positive.ofNat_toNat]

private theorem decode_zero_exp (mw ew : Int) (s : Bool) (p : positive) :
    decode_fields mw ew s p.toInt 0 =
      F754_finite s p (emin (mw + 1) (pow2 (ew - 1))) := by
  simp only [decode_fields, ↓reduceIte]
  exact match_positive p (F754_zero s)
    (fun p => F754_finite s p (emin (mw + 1) (pow2 (ew - 1))))
    (fun _ => F754_nan false .xH)

private theorem decode_nan_exp (mw ew : Int) (s : Bool) (p : positive)
    (h : pow2 ew - 1 ≠ 0) :
    decode_fields mw ew s p.toInt (pow2 ew - 1) = F754_nan s p := by
  simp only [decode_fields, h, ↓reduceIte]
  exact match_positive p (F754_infinity s) (F754_nan s) (fun _ => F754_nan false .xH)

private theorem decode_normal_exp (mw ew : Int) (s : Bool) (p : positive) (e : Int)
    (he0 : e ≠ 0) (hemax : e ≠ pow2 ew - 1) :
    decode_fields mw ew s (p.toInt - pow2 mw) e =
      F754_finite s p (e + emin (mw + 1) (pow2 (ew - 1)) - 1) := by
  simp only [decode_fields, he0, hemax, ↓reduceIte, sub_add_cancel]
  have hp := p.toNat_pos
  generalize hn : p.toNat = n
  cases n with
  | zero => omega
  | succ n =>
    simp only [positive.toInt, hn]
    rw [← hn, positive.ofNat_toNat]

private theorem decode_encoded (mw ew : Int) (Hmw : 0 < mw) (Hew : 0 < ew)
    (x : binary_float (mw + 1) (pow2 (ew - 1))) :
    decode_fields mw ew (split_bits_of_binary_float mw ew x).1.1
      (split_bits_of_binary_float mw ew x).1.2
      (split_bits_of_binary_float mw ew x).2 = B2FF (mw + 1) (pow2 (ew - 1)) x := by
  have hq := exp_power ew Hew
  have hem := pow2_pos (show 0 ≤ ew - 1 by omega)
  have hq0 : pow2 ew - 1 ≠ 0 := by omega
  cases x with
  | B754_zero s => rfl
  | B754_infinity s => simp only [split_bits_of_binary_float, decode_fields, hq0, ↓reduceIte, B2FF]
  | B754_nan s p h => exact decode_nan_exp mw ew s p hq0
  | B754_finite s m e h =>
    have hb := finite_bounds mw ew Hmw m e h
    simp only [split_bits_of_binary_float, B2FF]
    split <;> simp only
    · have he0 : e - emin (mw + 1) (pow2 (ew - 1)) + 1 ≠ 0 := by omega
      have hemax : e - emin (mw + 1) (pow2 (ew - 1)) + 1 ≠ pow2 ew - 1 := by
        dsimp only [emin] at hb ⊢
        omega
      rw [decode_normal_exp mw ew s m _ he0 hemax]
      congr 1
      omega
    · rename_i hm
      have hd := (digits_le_iff m mw (le_of_lt Hmw)).2 (by omega)
      have hc := h
      simp only [bounded, Bool.and_eq_true, canonical_mantissa, decide_eq_true_eq, fexp] at hc
      have he : e = emin (mw + 1) (pow2 (ew - 1)) := by omega
      rw [decode_zero_exp, ← he]

theorem binary_float_of_bits_of_binary_float (mw ew : Int) (Hmw : 0 < mw) (Hew : 0 < ew)
    (Hmax : mw + 1 < pow2 (ew - 1)) (x : binary_float (mw + 1) (pow2 (ew - 1))) :
    binary_float_of_bits mw ew Hmw Hew Hmax (bits_of_binary_float mw ew x) = x := by
  apply B2FF_inj
  rw [binary_float_of_bits, B2FF_FF2B]
  unfold binary_float_of_bits_aux
  rw [split_bits_of_binary_float_correct mw ew Hmw Hew]
  exact decode_encoded mw ew Hmw Hew x

private abbrev encode_full (mw ew : Int) (x : full_float) : Int :=
  match x with
  | F754_zero s => join_bits mw ew s 0 0
  | F754_infinity s => join_bits mw ew s 0 (pow2 ew - 1)
  | F754_nan s p => join_bits mw ew s p.toInt (pow2 ew - 1)
  | F754_finite s m e =>
    let mf := m.toInt - pow2 mw
    if 0 ≤ mf then join_bits mw ew s mf (e - emin (mw + 1) (pow2 (ew - 1)) + 1)
    else join_bits mw ew s m.toInt 0

private theorem encode_FF2B (mw ew : Int) (x : full_float)
    (hx : Binary.valid_binary (mw + 1) (pow2 (ew - 1)) x = true) :
    bits_of_binary_float mw ew (FF2B (mw + 1) (pow2 (ew - 1)) x hx) =
      encode_full mw ew x := by cases x <;> rfl

private theorem encode_decoded (mw ew : Int) (Hmw : 0 < mw) (s : Bool) (m e : Int)
    (hm : 0 ≤ m ∧ m < pow2 mw) :
    encode_full mw ew (decode_fields mw ew s m e) = join_bits mw ew s m e := by
  have hp := pow2_pos (le_of_lt Hmw)
  unfold decode_fields
  split
  · rename_i he0
    split
    · simp only [encode_full, he0]
      rfl
    · rename_i n
      have hm' : Int.ofNat (n + 1) < pow2 mw := by
        simpa only [Nat.succ_eq_add_one] using hm.2
      simp only [encode_full, toInt_ofNat_succ]
      rw [if_neg (by omega)]
      rw [he0]
    · omega
  · split
    · rename_i hemax
      split
      · simp only [encode_full, hemax]
        rfl
      · rename_i n
        simp only [encode_full, toInt_ofNat_succ, hemax]
      · omega
    · split
      · rename_i n hmn
        simp only [encode_full, toInt_ofNat_succ, ← hmn]
        rw [if_pos (by omega)]
        congr 1 <;> omega
      · rename_i hmn
        have hmpos : 0 < m + pow2 mw := by omega
        cases h : m + pow2 mw with
        | negSucc n => omega
        | ofNat n =>
          cases n with
          | zero => have : (Int.ofNat 0 : Int) = 0 := rfl; omega
          | succ n => exact False.elim (hmn n h)

theorem bits_of_binary_float_of_bits (mw ew : Int) (Hmw : 0 < mw) (Hew : 0 < ew)
    (Hmax : mw + 1 < pow2 (ew - 1)) (x : Int)
    (hx : 0 ≤ x ∧ x < pow2 (mw + ew + 1)) :
    bits_of_binary_float mw ew (binary_float_of_bits mw ew Hmw Hew Hmax x) = x := by
  rw [binary_float_of_bits, encode_FF2B]
  unfold binary_float_of_bits_aux
  dsimp only [split_bits]
  have hp := pow2_pos (le_of_lt Hmw)
  rw [encode_decoded mw ew Hmw _ _ _
    ⟨Int.emod_nonneg _ (ne_of_gt hp), Int.emod_lt_of_pos _ hp⟩]
  exact join_split_bits mw ew Hmw Hew x hx

-- Preserve transparent Coq type aliases during Lean instance synthesis.
@[reducible] def binary32 : Type := binary_float 24 128
@[reducible] def binary64 : Type := binary_float 53 1024

def default_nan_pl32 : {x : binary32 // is_nan 24 128 x = true} :=
  ⟨B754_nan false (Nat.rec .xH (fun _ p => positive.xO p) 22) (by decide), rfl⟩

def unop_nan_pl32 (f : binary32) : {x : binary32 // is_nan 24 128 x = true} :=
  match f with
  | B754_nan s p h => ⟨B754_nan s p h, rfl⟩
  | _ => default_nan_pl32

def binop_nan_pl32 (f1 f2 : binary32) : {x : binary32 // is_nan 24 128 x = true} :=
  match f1, f2 with
  | B754_nan s p h, _ => ⟨B754_nan s p h, rfl⟩
  | _, B754_nan s p h => ⟨B754_nan s p h, rfl⟩
  | _, _ => default_nan_pl32

def ternop_nan_pl32 (f1 f2 f3 : binary32) : {x : binary32 // is_nan 24 128 x = true} :=
  match f1, f2, f3 with
  | B754_nan s p h, _, _ => ⟨B754_nan s p h, rfl⟩
  | _, B754_nan s p h, _ => ⟨B754_nan s p h, rfl⟩
  | _, _, B754_nan s p h => ⟨B754_nan s p h, rfl⟩
  | _, _, _ => default_nan_pl32

def b32_erase : binary32 → binary32 := erase 24 128
def b32_opp : binary32 → binary32 := Bopp 24 128 unop_nan_pl32
def b32_plus : BinarySingleNaN.mode → binary32 → binary32 → binary32 :=
  Bplus 24 128 ⟨by decide⟩ ⟨by decide⟩ binop_nan_pl32
def b32_minus : BinarySingleNaN.mode → binary32 → binary32 → binary32 :=
  Bminus 24 128 ⟨by decide⟩ ⟨by decide⟩ binop_nan_pl32
def b32_mult : BinarySingleNaN.mode → binary32 → binary32 → binary32 :=
  Bmult 24 128 ⟨by decide⟩ ⟨by decide⟩ binop_nan_pl32
def b32_div : BinarySingleNaN.mode → binary32 → binary32 → binary32 :=
  Bdiv 24 128 ⟨by decide⟩ ⟨by decide⟩ binop_nan_pl32
def b32_compare : binary32 → binary32 → Option Ordering := Bcompare 24 128
def b32_of_bits : Int → binary32 := binary_float_of_bits 23 8 (by decide) (by decide) (by decide)
def bits_of_b32 : binary32 → Int := bits_of_binary_float 23 8

def default_nan_pl64 : {x : binary64 // is_nan 53 1024 x = true} :=
  ⟨B754_nan false (Nat.rec .xH (fun _ p => positive.xO p) 51) (by decide), rfl⟩

def unop_nan_pl64 (f : binary64) : {x : binary64 // is_nan 53 1024 x = true} :=
  match f with
  | B754_nan s p h => ⟨B754_nan s p h, rfl⟩
  | _ => default_nan_pl64

def binop_nan_pl64 (f1 f2 : binary64) : {x : binary64 // is_nan 53 1024 x = true} :=
  match f1, f2 with
  | B754_nan s p h, _ => ⟨B754_nan s p h, rfl⟩
  | _, B754_nan s p h => ⟨B754_nan s p h, rfl⟩
  | _, _ => default_nan_pl64

def ternop_nan_pl64 (f1 f2 f3 : binary64) : {x : binary64 // is_nan 53 1024 x = true} :=
  match f1, f2, f3 with
  | B754_nan s p h, _, _ => ⟨B754_nan s p h, rfl⟩
  | _, B754_nan s p h, _ => ⟨B754_nan s p h, rfl⟩
  | _, _, B754_nan s p h => ⟨B754_nan s p h, rfl⟩
  | _, _, _ => default_nan_pl64

def b64_erase : binary64 → binary64 := erase 53 1024
def b64_opp : binary64 → binary64 := Bopp 53 1024 unop_nan_pl64
def b64_plus : BinarySingleNaN.mode → binary64 → binary64 → binary64 :=
  Bplus 53 1024 ⟨by decide⟩ ⟨by decide⟩ binop_nan_pl64
def b64_minus : BinarySingleNaN.mode → binary64 → binary64 → binary64 :=
  Bminus 53 1024 ⟨by decide⟩ ⟨by decide⟩ binop_nan_pl64
def b64_mult : BinarySingleNaN.mode → binary64 → binary64 → binary64 :=
  Bmult 53 1024 ⟨by decide⟩ ⟨by decide⟩ binop_nan_pl64
def b64_div : BinarySingleNaN.mode → binary64 → binary64 → binary64 :=
  Bdiv 53 1024 ⟨by decide⟩ ⟨by decide⟩ binop_nan_pl64
def b64_compare : binary64 → binary64 → Option Ordering := Bcompare 53 1024
def b64_of_bits : Int → binary64 := binary_float_of_bits 52 11 (by decide) (by decide) (by decide)
def bits_of_b64 : binary64 → Int := bits_of_binary_float 52 11

end Flocq.IEEE754.Bits

namespace Flocq.IEEE754
export Bits
  (binary32 binary64 bits_of_binary_float binary_float_of_bits b32_of_bits
    b64_of_bits bits_of_b32 bits_of_b64 bits_of_binary_float_range)
end Flocq.IEEE754
