import Coq.Floats.SpecFloat
import Flocq.Core.Zaux
import Mathlib.Tactic.Linarith

/-! Digit computation and the binary specialization from `Core/Digits.v`. -/
namespace Flocq.Core.Digits

open Coq.Numbers.BinNums
open Flocq.Core.Zaux

export Coq.Floats.SpecFloat (digits2_pos Zdigits2)

def digits2_Pnat : positive → Nat
  | .xH => 0
  | .xO p | .xI p => digits2_Pnat p + 1

theorem digits2_Pnat_correct (n : positive) :
    let d := digits2_Pnat n
    (2 : Int) ^ d ≤ n.toInt ∧ n.toInt < (2 : Int) ^ (d + 1) := by
  induction n with
  | xH => decide
  | xO p ih =>
    dsimp only [digits2_Pnat, positive.toInt, positive.toNat] at ih ⊢
    push_cast
    simp only [pow_succ] at ih ⊢
    constructor <;> omega
  | xI p ih =>
    dsimp only [digits2_Pnat, positive.toInt, positive.toNat] at ih ⊢
    push_cast
    simp only [pow_succ] at ih ⊢
    constructor <;> omega

def Zdigits_aux (beta : radix) (p nb pow : Int) : Nat → Int
  | 0 => nb
  | n + 1 => if p < pow then nb else Zdigits_aux beta p (nb + 1) (beta.radix_val * pow) n

def Zdigits (beta : radix) (n : Int) : Int :=
  if n = 0 then 0 else
    Zdigits_aux beta (n.natAbs : Int) 1 beta.radix_val (digits2_Pnat (positive.ofNat n.natAbs))

private theorem digits_aux_binary (p : Int) (n k : Nat)
    (h : (2 : Int) ^ (k + n) ≤ p) :
    Zdigits_aux radix2 p (k + 1) (2 ^ (k + 1)) n = k + n + 1 := by
  induction n generalizing k with
  | zero => simp only [Zdigits_aux, Nat.cast_zero, add_zero]
  | succ n ih =>
    have hp : (2 : Int) ^ (k + 1) ≤ p :=
      le_trans (pow_le_pow_right₀ (by decide) (by omega)) h
    simp only [Zdigits_aux, not_lt.mpr hp, ↓reduceIte]
    have he : (2 : Int) * 2 ^ (k + 1) = 2 ^ ((k + 1) + 1) := by
      exact (mul_comm _ _).trans (pow_succ _ _).symm
    change Zdigits_aux radix2 p ((k : Int) + 1 + 1) (2 * 2 ^ (k + 1)) n = _
    rw [he]
    have hh : (2 : Int) ^ (k + 1 + n) ≤ p := by
      rw [show k + 1 + n = k + (n + 1) by omega]
      exact h
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_succ, add_assoc, add_comm,
      add_left_comm] using ih (k + 1) hh

theorem Z_of_nat_S_digits2_Pnat (m : positive) :
    ((digits2_Pnat m + 1 : Nat) : Int) = Zdigits radix2 m.toInt := by
  have hm := m.toNat_pos
  have hcast : m.toInt.natAbs = m.toNat := rfl
  simp only [Zdigits, ne_of_gt m.toInt_pos, ↓reduceIte, hcast, positive.ofNat_toNat]
  have h := digits_aux_binary m.toInt (digits2_Pnat m) 0
    (by simpa only [Nat.zero_add] using (digits2_Pnat_correct m).1)
  simpa only [Nat.cast_zero, zero_add, Nat.cast_add, Nat.cast_one] using h.symm

theorem Zpos_digits2_pos (m : positive) :
    (digits2_pos m).toInt = Zdigits radix2 m.toInt := by
  rw [← Z_of_nat_S_digits2_Pnat]
  induction m with
  | xH => rfl
  | xO p ih | xI p ih =>
    simpa [Coq.Floats.SpecFloat.digits2_pos, digits2_Pnat, positive.toInt,
      positive.toNat_succ] using ih

theorem Zdigits_abs (beta : radix) (n : Int) : Zdigits beta |n| = Zdigits beta n := by
  simp only [Zdigits, abs_eq_zero, Int.natAbs_abs]

theorem Zdigits_opp (beta : radix) (n : Int) : Zdigits beta (-n) = Zdigits beta n := by
  simp only [Zdigits, neg_eq_zero, Int.natAbs_neg]

theorem Zdigits2_Zdigits (n : Int) : Zdigits2 n = Zdigits radix2 n := by
  by_cases hn : n = 0
  · simp only [hn, Zdigits2, Zdigits, ↓reduceIte]
  · have hp : (positive.ofNat n.natAbs).toInt = |n| := by
      simp only [positive.toInt, positive.toNat_ofNat]
      have : 0 < n.natAbs := Int.natAbs_pos.mpr hn
      rw [max_eq_left (by omega)]
      exact Int.natCast_natAbs n
    rw [Zdigits2, if_neg hn, Zpos_digits2_pos, hp, Zdigits_abs]

end Flocq.Core.Digits
