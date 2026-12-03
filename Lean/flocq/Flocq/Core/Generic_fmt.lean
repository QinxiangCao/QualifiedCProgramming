import Flocq.Core.Float_prop

namespace Flocq.Core.Generic_fmt

open Flocq.Core.Zaux Flocq.Core.Raux Flocq.Core.Defs Flocq.Core.Float_prop

/-! Source definitions and canonical-format prerequisites from `Core/Generic_fmt.v`. -/

noncomputable def cexp (beta : radix) (fexp : Int -> Int) (x : Real) : Int :=
  fexp ((mag beta x : mag_prop beta x) : Int)

def canonical (beta : radix) (fexp : Int → Int) (f : float beta) : Prop :=
  f.Fexp = cexp beta fexp (F2R f)

noncomputable def scaled_mantissa (beta : radix) (fexp : Int -> Int)
    (x : Real) : Real :=
  x * bpow beta (-cexp beta fexp x)

def generic_format (beta : radix) (fexp : Int -> Int) (x : Real) : Prop :=
  x = F2R (float.mk (Ztrunc (scaled_mantissa beta fexp x))
    (cexp beta fexp x) : float beta)

section Format

variable (beta : radix) (fexp : Int → Int)

theorem generic_format_0 : generic_format beta fexp 0 := by
  unfold generic_format scaled_mantissa
  rw [zero_mul, show Ztrunc 0 = 0 by simpa only [Int.cast_zero] using Ztrunc_IZR 0,
    F2R_0]

theorem cexp_opp (x : Real) : cexp beta fexp (-x) = cexp beta fexp x := by
  unfold cexp
  rw [mag_opp]

theorem cexp_abs (x : Real) : cexp beta fexp |x| = cexp beta fexp x := by
  unfold cexp
  rw [mag_abs]

theorem canonical_generic_format (x : Real) (h : generic_format beta fexp x) :
    ∃ f : float beta, x = F2R f ∧ canonical beta fexp f := by
  refine ⟨Float beta (Ztrunc (scaled_mantissa beta fexp x)) (cexp beta fexp x), h, ?_⟩
  change cexp beta fexp x = cexp beta fexp _
  rw [← h]

theorem generic_format_F2R (m e : Int)
    (h : m ≠ 0 → cexp beta fexp (F2R (Float beta m e)) ≤ e) :
    generic_format beta fexp (F2R (Float beta m e)) := by
  by_cases hm : m = 0
  · subst m
    rw [F2R_0]
    exact generic_format_0 beta fexp
  · let c := cexp beta fexp (F2R (Float beta m e))
    have he : 0 ≤ e - c := sub_nonneg.mpr (h hm)
    have hp : bpow beta (e - c) = ((beta.radix_val ^ (e - c).toNat : Int) : Real) := by
      rw [bpow, ← Int.toNat_of_nonneg he]
      simp only [zpow_natCast, Int.cast_pow, Int.toNat_natCast]
    have hs : scaled_mantissa beta fexp (F2R (Float beta m e)) =
        ((m * beta.radix_val ^ (e - c).toNat : Int) : Real) := by
      change (m : Real) * bpow beta e * bpow beta (-c) = _
      rw [mul_assoc, ← bpow_plus, ← sub_eq_add_neg, hp, Int.cast_mul]
    unfold generic_format
    rw [hs, Ztrunc_IZR]
    have hb : scaled_mantissa beta fexp (F2R (Float beta m e)) * bpow beta c =
        F2R (Float beta m e) := by
      change F2R (Float beta m e) * bpow beta (-c) * bpow beta c = _
      rw [mul_assoc, ← bpow_plus, neg_add_cancel]
      simp only [bpow, zpow_zero, mul_one]
    exact hb.symm.trans (by rw [hs]; rfl)

theorem canonical_opp (m e : Int) (h : canonical beta fexp (Float beta m e)) :
    canonical beta fexp (Float beta (-m) e) := by
  simpa only [canonical, F2R_Zopp, cexp_opp] using h

theorem canonical_abs (m e : Int) (h : canonical beta fexp (Float beta m e)) :
    canonical beta fexp (Float beta |m| e) := by
  simpa only [canonical, F2R_Zabs, cexp_abs] using h

theorem canonical_0 : canonical beta fexp (Float beta 0 (fexp (mag beta 0 : Int))) := by
  change fexp (mag beta 0 : Int) = cexp beta fexp (F2R (Float beta 0 _))
  rw [F2R_0]
  rfl

theorem canonical_unique (f1 f2 : float beta)
    (h1 : canonical beta fexp f1) (h2 : canonical beta fexp f2)
    (h : F2R f1 = F2R f2) : f1 = f2 := by
  rcases f1 with ⟨m1, e1⟩
  rcases f2 with ⟨m2, e2⟩
  have he : e1 = e2 := h1.trans ((congrArg (cexp beta fexp) h).trans h2.symm)
  subst e2
  have hm := eq_F2R beta e1 m1 m2 h
  subst m2
  rfl

theorem scaled_mantissa_mult_bpow (x : Real) :
    scaled_mantissa beta fexp x * bpow beta (cexp beta fexp x) = x := by
  rw [scaled_mantissa, mul_assoc, ← bpow_plus, neg_add_cancel]
  simp only [bpow, zpow_zero, mul_one]

theorem scaled_mantissa_generic (x : Real) (h : generic_format beta fexp x) :
    scaled_mantissa beta fexp x = (Ztrunc (scaled_mantissa beta fexp x) : Real) := by
  apply (mul_left_inj' (ne_of_gt (bpow_gt_0 beta (cexp beta fexp x)))).mp
  exact (scaled_mantissa_mult_bpow beta fexp x).trans h

theorem scaled_mantissa_0 : scaled_mantissa beta fexp 0 = 0 := zero_mul _

theorem scaled_mantissa_opp (x : Real) :
    scaled_mantissa beta fexp (-x) = -scaled_mantissa beta fexp x := by
  simp only [scaled_mantissa, cexp_opp, neg_mul]

theorem scaled_mantissa_abs (x : Real) :
    scaled_mantissa beta fexp |x| = |scaled_mantissa beta fexp x| := by
  simp only [scaled_mantissa, cexp_abs, abs_mul, abs_of_pos (bpow_gt_0 beta _)]

theorem generic_format_opp (x : Real) (h : generic_format beta fexp x) :
    generic_format beta fexp (-x) := by
  simpa only [generic_format, scaled_mantissa_opp, cexp_opp, Ztrunc_opp, F2R_Zopp]
    using congrArg Neg.neg h

theorem generic_format_abs (x : Real) (h : generic_format beta fexp x) :
    generic_format beta fexp |x| := by
  simpa only [generic_format, scaled_mantissa_abs, cexp_abs, Ztrunc_abs, F2R_Zabs]
    using congrArg abs h

theorem generic_format_abs_inv (x : Real) (h : generic_format beta fexp |x|) :
    generic_format beta fexp x := by
  by_cases hx : 0 ≤ x
  · simpa only [abs_of_nonneg hx] using h
  · have hn := generic_format_opp beta fexp |x| h
    simpa only [abs_of_neg (lt_of_not_ge hx), neg_neg] using hn

theorem cexp_fexp (x : Real) (ex : Int)
    (h : bpow beta (ex - 1) ≤ |x| ∧ |x| < bpow beta ex) :
    cexp beta fexp x = fexp ex := by
  unfold cexp
  rw [mag_unique beta x ex h]

theorem cexp_fexp_pos (x : Real) (ex : Int)
    (h : bpow beta (ex - 1) ≤ x ∧ x < bpow beta ex) :
    cexp beta fexp x = fexp ex := by
  unfold cexp
  rw [mag_unique_pos beta x ex h]

theorem generic_format_canonical (f : float beta) (h : canonical beta fexp f) :
    generic_format beta fexp (F2R f) := by
  rcases f with ⟨m, e⟩
  change e = cexp beta fexp _ at h
  unfold generic_format scaled_mantissa
  rw [← h]
  have hm : F2R (Float beta m e) * bpow beta (-e) = (m : Real) := by
    rw [F2R, mul_assoc, ← bpow_plus, add_neg_cancel]
    simp only [bpow, zpow_zero, mul_one]
  rw [hm, Ztrunc_IZR]

end Format

noncomputable def round (beta : radix) (fexp : Int -> Int)
    (rnd : Real -> Int) (x : Real) : Real :=
  F2R (float.mk (rnd (scaled_mantissa beta fexp x))
    (cexp beta fexp x) : float beta)

/- `Znearest` and `ZnearestA` occur later in the same Coq source file. -/
noncomputable def Znearest (choice : Int -> Bool) (x : Real) : Int :=
  let n := Zfloor x
  let remainder := x - (n : Real)
  if remainder < (1 / 2 : Real) then n
  else if (1 / 2 : Real) < remainder then Zceil x
  else if choice n then Zceil x else n

noncomputable abbrev ZnearestA : Real -> Int :=
  Znearest fun n => decide (0 <= n)

theorem generic_inclusion_mag (beta : radix) (fexp1 fexp2 : Int → Int) (x : Real)
    (he : x ≠ 0 → fexp2 (mag beta x : Int) ≤ fexp1 (mag beta x : Int))
    (hx : generic_format beta fexp1 x) : generic_format beta fexp2 x := by
  by_cases hz : x = 0
  · subst x
    exact generic_format_0 beta fexp2
  · change x = F2R (Float beta (Ztrunc (scaled_mantissa beta fexp1 x))
        (cexp beta fexp1 x)) at hx
    rw [hx]
    apply generic_format_F2R
    intro _
    rw [← hx]
    exact he hz

end Flocq.Core.Generic_fmt

namespace Flocq.Core
export Generic_fmt (cexp scaled_mantissa generic_format round Znearest ZnearestA)
end Flocq.Core
