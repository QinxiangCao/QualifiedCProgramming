import Flocq.Core.Defs

/-! Source `Core/Float_prop.v`: order, sign, and scaling prerequisites. -/
namespace Flocq.Core.Float_prop

open Flocq.Core.Zaux Flocq.Core.Raux Flocq.Core.Defs

variable (beta : radix)

theorem le_F2R (e m1 m2 : Int)
    (h : F2R (Float beta m1 e) ≤ F2R (Float beta m2 e)) : m1 ≤ m2 := by
  exact_mod_cast (mul_le_mul_iff_left₀ (bpow_gt_0 beta e)).mp h

theorem F2R_le (m1 m2 e : Int) (h : m1 ≤ m2) :
    F2R (Float beta m1 e) ≤ F2R (Float beta m2 e) :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast h) (bpow_ge_0 beta e)

theorem lt_F2R (e m1 m2 : Int)
    (h : F2R (Float beta m1 e) < F2R (Float beta m2 e)) : m1 < m2 := by
  exact_mod_cast (mul_lt_mul_iff_left₀ (bpow_gt_0 beta e)).mp h

theorem F2R_lt (e m1 m2 : Int) (h : m1 < m2) :
    F2R (Float beta m1 e) < F2R (Float beta m2 e) :=
  mul_lt_mul_of_pos_right (by exact_mod_cast h) (bpow_gt_0 beta e)

theorem F2R_eq (e m1 m2 : Int) (h : m1 = m2) :
    F2R (Float beta m1 e) = F2R (Float beta m2 e) := by rw [h]

theorem eq_F2R (e m1 m2 : Int)
    (h : F2R (Float beta m1 e) = F2R (Float beta m2 e)) : m1 = m2 :=
  le_antisymm (le_F2R beta e m1 m2 h.le) (le_F2R beta e m2 m1 h.ge)

theorem F2R_Zabs (m e : Int) :
    F2R (Float beta |m| e) = |F2R (Float beta m e)| := by
  simp only [F2R, Int.cast_abs, abs_mul, abs_of_pos (bpow_gt_0 beta e)]

theorem F2R_Zopp (m e : Int) : F2R (Float beta (-m) e) = -F2R (Float beta m e) := by
  simp only [F2R, Int.cast_neg, neg_mul]

theorem F2R_cond_Zopp (b : Bool) (m e : Int) :
    F2R (Float beta (Coq.Floats.SpecFloat.cond_Zopp b m) e) =
      cond_Ropp b (F2R (Float beta m e)) := by
  rw [F2R, IZR_cond_Zopp, ← cond_Ropp_mult_l]
  rfl

theorem F2R_0 (e : Int) : F2R (Float beta 0 e) = 0 := by simp only [F2R, Int.cast_zero, zero_mul]

theorem eq_0_F2R (m e : Int) (h : F2R (Float beta m e) = 0) : m = 0 :=
  eq_F2R beta e m 0 (h.trans (F2R_0 beta e).symm)

theorem ge_0_F2R (m e : Int) (h : 0 ≤ F2R (Float beta m e)) : 0 ≤ m :=
  le_F2R beta e 0 m (by simpa only [F2R_0] using h)

theorem le_0_F2R (m e : Int) (h : F2R (Float beta m e) ≤ 0) : m ≤ 0 :=
  le_F2R beta e m 0 (by simpa only [F2R_0] using h)

theorem gt_0_F2R (m e : Int) (h : 0 < F2R (Float beta m e)) : 0 < m :=
  lt_F2R beta e 0 m (by simpa only [F2R_0] using h)

theorem lt_0_F2R (m e : Int) (h : F2R (Float beta m e) < 0) : m < 0 :=
  lt_F2R beta e m 0 (by simpa only [F2R_0] using h)

theorem F2R_ge_0 (f : float beta) (h : 0 ≤ f.Fnum) : 0 ≤ F2R f :=
  mul_nonneg (by exact_mod_cast h) (bpow_ge_0 beta f.Fexp)

theorem F2R_le_0 (f : float beta) (h : f.Fnum ≤ 0) : F2R f ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) (bpow_ge_0 beta f.Fexp)

theorem F2R_gt_0 (f : float beta) (h : 0 < f.Fnum) : 0 < F2R f :=
  mul_pos (by exact_mod_cast h) (bpow_gt_0 beta f.Fexp)

theorem F2R_lt_0 (f : float beta) (h : f.Fnum < 0) : F2R f < 0 :=
  mul_neg_of_neg_of_pos (by exact_mod_cast h) (bpow_gt_0 beta f.Fexp)

theorem F2R_neq_0 (f : float beta) (h : f.Fnum ≠ 0) : F2R f ≠ 0 :=
  mul_ne_zero (by exact_mod_cast h) (ne_of_gt (bpow_gt_0 beta f.Fexp))

theorem Fnum_ge_0 (f : float beta) (h : 0 ≤ F2R f) : 0 ≤ f.Fnum :=
  ge_0_F2R beta f.Fnum f.Fexp h

theorem Fnum_le_0 (f : float beta) (h : F2R f ≤ 0) : f.Fnum ≤ 0 :=
  le_0_F2R beta f.Fnum f.Fexp h

theorem F2R_bpow (e : Int) : F2R (Float beta 1 e) = bpow beta e := by
  simp only [F2R, Int.cast_one, one_mul]

theorem bpow_le_F2R (m e : Int) (h : 0 < m) : bpow beta e ≤ F2R (Float beta m e) := by
  rw [← F2R_bpow beta e]
  exact F2R_le beta 1 m e h

end Flocq.Core.Float_prop
