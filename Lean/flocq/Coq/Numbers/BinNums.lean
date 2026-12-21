import Lean.Elab.Tactic.Omega

/-! The `positive` slice of Coq 8.20.1 `Numbers/BinNums.v`.
`Int` and `Nat` remain the host representations of `Z` and `N`.
The operations in `positive` below are Lean compatibility helpers, not
declarations attributed to `BinNums.v`.+-/

namespace Coq.Numbers.BinNums

inductive positive : Type where
  | xI (p : positive)
  | xO (p : positive)
  | xH
  deriving DecidableEq, Repr

export positive (xI xO xH)

-- The source Defaults interface chooses the constructive positive value 1.
instance positive_inhabited : Inhabited positive := ⟨positive.xH⟩

namespace positive

def toNat : positive → Nat
  | xI p => 2 * toNat p + 1
  | xO p => 2 * toNat p
  | xH => 1

def toInt (p : positive) : Int := p.toNat

def succ : positive → positive
  | xI p => xO (succ p)
  | xO p => xI p
  | xH => xO xH

private def ofNatAux : Nat → Nat → positive
  | 0, _ => xH
  | fuel + 1, n =>
      if n < 2 then xH
      else if n % 2 = 0 then xO (ofNatAux fuel (n / 2)) else xI (ofNatAux fuel (n / 2))

-- Fuel decreases structurally; the number itself halves on each recursive call.
def ofNat (n : Nat) : positive := ofNatAux n n

def ofInt (n : Int) : positive := ofNat n.toNat

instance (n : Nat) [NeZero n] : OfNat positive n := ⟨ofNat n⟩

def shiftLeft (p : positive) : Nat → positive
  | 0 => p
  | n + 1 => xO (shiftLeft p n)

def mul (p q : positive) : positive := ofNat (p.toNat * q.toNat)
def sub (p q : positive) : positive := ofNat (p.toNat - q.toNat)

theorem toNat_pos (p : positive) : 0 < p.toNat := by
  induction p <;> simp only [toNat] <;> omega

theorem toNat_succ (p : positive) : (succ p).toNat = p.toNat + 1 := by
  induction p <;> simp only [succ, toNat] <;> omega

private theorem toNat_ofNatAux (fuel n : Nat) (h : n ≤ fuel) :
    (ofNatAux fuel n).toNat = max n 1 := by
  induction fuel generalizing n with
  | zero =>
      have : n = 0 := by omega
      subst n
      rfl
  | succ fuel ih =>
      simp only [ofNatAux]
      split
      · simp only [toNat]; omega
      · have hn : n / 2 ≤ fuel := by omega
        split <;> simp only [toNat, ih (n / 2) hn] <;> omega

theorem toNat_ofNat (n : Nat) : (ofNat n).toNat = max n 1 :=
  toNat_ofNatAux n n (Nat.le_refl n)

theorem toNat_inj (p q : positive) (h : p.toNat = q.toNat) : p = q := by
  induction p generalizing q with
  | xH =>
      cases q with
      | xH => rfl
      | xO q | xI q => have := toNat_pos q; simp only [toNat] at h; omega
  | xO p ih =>
      cases q with
      | xH => have := toNat_pos p; simp only [toNat] at h; omega
      | xI q => simp only [toNat] at h; omega
      | xO q => congr 1; apply ih; simp only [toNat] at h; omega
  | xI p ih =>
      cases q with
      | xH => have := toNat_pos p; simp only [toNat] at h; omega
      | xO q => simp only [toNat] at h; omega
      | xI q => congr 1; apply ih; simp only [toNat] at h; omega

theorem ofNat_toNat (p : positive) : ofNat p.toNat = p := by
  apply toNat_inj
  rw [toNat_ofNat]
  have := toNat_pos p
  omega

theorem toInt_pos (p : positive) : 0 < p.toInt := by
  change 0 < (p.toNat : Int)
  exact_mod_cast p.toNat_pos

theorem toInt_ofInt (n : Int) (h : 0 < n) : (ofInt n).toInt = n := by
  simp only [ofInt, toInt, toNat_ofNat]
  omega

theorem toNat_shiftLeft (p : positive) (n : Nat) :
    (p.shiftLeft n).toNat = p.toNat * 2 ^ n := by
  induction n with
  | zero => simp only [shiftLeft, Nat.pow_zero, Nat.mul_one]
  | succ n ih =>
    simp only [shiftLeft, toNat, ih, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm]

end positive
end Coq.Numbers.BinNums
