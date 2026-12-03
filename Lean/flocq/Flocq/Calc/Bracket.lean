import Coq.Floats.SpecFloat
import Flocq.Core.Float_prop

/-! Source `Calc/Bracket.v`: locations and real-valued interval relations. -/
namespace Flocq.Calc.Bracket

abbrev location := Coq.Floats.SpecFloat.location
export Coq.Floats.SpecFloat.location (loc_Exact loc_Inexact)

open Flocq.Core.Zaux Flocq.Core.Raux Flocq.Core.Defs Flocq.Core.Float_prop

noncomputable def inbetween_loc (d u x : Real) : location :=
  match Rcompare x d with
  | .gt => loc_Inexact (Rcompare x ((d + u) / 2))
  | _ => loc_Exact

inductive inbetween : Real → Real → Real → location → Prop where
  | inbetween_Exact (d u x : Real) : x = d → inbetween d u x loc_Exact
  | inbetween_Inexact (d u x : Real) (l : Ordering) :
      d < x ∧ x < u → Rcompare x ((d + u) / 2) = l → inbetween d u x (loc_Inexact l)

export inbetween (inbetween_Exact inbetween_Inexact)

theorem inbetween_spec (d u x : Real) (h : d ≤ x ∧ x < u) :
    inbetween d u x (inbetween_loc d u x) := by
  by_cases hx : x = d
  · unfold inbetween_loc
    rw [Rcompare_Eq x d hx]
    exact inbetween_Exact d u x hx
  · have hdx : d < x := lt_of_le_of_ne h.1 (Ne.symm hx)
    unfold inbetween_loc
    rw [Rcompare_Gt x d hdx]
    exact inbetween_Inexact d u x _ ⟨hdx, h.2⟩ rfl

theorem inbetween_unique (d u x : Real) (l l' : location)
    (h : inbetween d u x l) (h' : inbetween d u x l') : l = l' := by
  cases h <;> cases h' <;> grind

theorem inbetween_bounds (d u : Real) (hdu : d < u) (x : Real) (l : location)
    (h : inbetween d u x l) : d ≤ x ∧ x < u := by
  cases h with
  | inbetween_Exact hx => subst x; exact ⟨le_refl _, hdu⟩
  | inbetween_Inexact _ hx _ => exact ⟨hx.1.le, hx.2⟩

theorem inbetween_bounds_not_Eq (d u x : Real) (l : location)
    (h : inbetween d u x l) (hl : l ≠ loc_Exact) : d < x ∧ x < u := by
  cases h with
  | inbetween_Exact => exact (hl rfl).elim
  | inbetween_Inexact _ hx _ => exact hx

theorem inbetween_distance_inexact (d u x : Real) (l : Ordering)
    (h : inbetween d u x (loc_Inexact l)) : Rcompare (x - d) (u - x) = l := by
  cases h with
  | inbetween_Inexact _ _ hl => rw [Rcompare_middle]; exact hl

theorem inbetween_distance_inexact_abs (d u x : Real) (l : Ordering)
    (h : inbetween d u x (loc_Inexact l)) : Rcompare |d - x| |u - x| = l := by
  have hb := inbetween_bounds_not_Eq d u x _ h (by intro h; cases h)
  rw [abs_of_nonpos (by linarith : d - x ≤ 0), abs_of_nonneg (by linarith : 0 ≤ u - x)]
  rw [neg_sub]
  exact inbetween_distance_inexact d u x l h

theorem inbetween_ex (d u : Real) (l : location) (hdu : d < u) :
    ∃ x, inbetween d u x l := by
  cases l with
  | loc_Exact => exact ⟨d, inbetween_Exact d u d rfl⟩
  | loc_Inexact c =>
    cases c with
    | lt =>
      refine ⟨(3 * d + u) / 4, inbetween_Inexact _ _ _ _ ?_ ?_⟩
      · constructor <;> linarith
      · apply Rcompare_Lt; linarith
    | eq =>
      refine ⟨(d + u) / 2, inbetween_Inexact _ _ _ _ ?_ ?_⟩
      · constructor <;> linarith
      · exact Rcompare_Eq _ _ rfl
    | gt =>
      refine ⟨(d + 3 * u) / 4, inbetween_Inexact _ _ _ _ ?_ ?_⟩
      · constructor <;> linarith
      · apply Rcompare_Gt; linarith

theorem inbetween_plus_compat (x d u : Real) (l : location) (t : Real)
    (h : inbetween x d u l) : inbetween (x + t) (d + t) (u + t) l := by
  cases h with
  | inbetween_Exact hx => exact inbetween_Exact _ _ _ (by rw [hx])
  | inbetween_Inexact c hx hl =>
    refine inbetween_Inexact _ _ _ c ⟨add_lt_add_right hx.1 t, add_lt_add_right hx.2 t⟩ ?_
    rw [show (x + t + (d + t)) / 2 = (x + d) / 2 + t by ring, Rcompare_plus_r]
    exact hl

theorem inbetween_plus_reg (x d u : Real) (l : location) (t : Real)
    (h : inbetween (x + t) (d + t) (u + t) l) : inbetween x d u l := by
  simpa only [add_neg_cancel_right] using inbetween_plus_compat _ _ _ l (-t) h

theorem inbetween_mult_compat (x d u : Real) (l : location) (s : Real)
    (hs : 0 < s) (h : inbetween x d u l) : inbetween (x * s) (d * s) (u * s) l := by
  cases h with
  | inbetween_Exact hx => exact inbetween_Exact _ _ _ (by rw [hx])
  | inbetween_Inexact c hx hl =>
    refine inbetween_Inexact _ _ _ c
      ⟨mul_lt_mul_of_pos_right hx.1 hs, mul_lt_mul_of_pos_right hx.2 hs⟩ ?_
    rw [show (x * s + d * s) / 2 = (x + d) / 2 * s by ring, Rcompare_mult_r _ _ _ hs]
    exact hl

theorem inbetween_mult_reg (x d u : Real) (l : location) (s : Real)
    (hs : 0 < s) (h : inbetween (x * s) (d * s) (u * s) l) : inbetween x d u l := by
  simpa only [mul_inv_cancel_right₀ (ne_of_gt hs)] using
    inbetween_mult_compat _ _ _ l s⁻¹ (inv_pos.mpr hs) h

def inbetween_float (beta : radix) (m e : Int) (x : Real) (l : location) : Prop :=
  inbetween (F2R (Float beta m e)) (F2R (Float beta (m + 1) e)) x l

theorem inbetween_float_bounds (beta : radix) (x : Real) (m e : Int) (l : location)
    (h : inbetween_float beta m e x l) :
    F2R (Float beta m e) ≤ x ∧ x < F2R (Float beta (m + 1) e) :=
  inbetween_bounds _ _ (F2R_lt beta e m (m + 1) (by omega)) x l h

def inbetween_int (m : Int) (x : Real) (l : location) : Prop :=
  inbetween (m : Real) ((m + 1 : Int) : Real) x l

theorem inbetween_float_ex (beta : radix) (m e : Int) (l : location) :
    ∃ x, inbetween_float beta m e x l :=
  inbetween_ex _ _ l (F2R_lt beta e m (m + 1) (by omega))

theorem inbetween_float_unique (beta : radix) (x : Real) (e m : Int) (l : location)
    (m' : Int) (l' : location) (h : inbetween_float beta m e x l)
    (h' : inbetween_float beta m' e x l') : m = m' ∧ l = l' := by
  have h1 := inbetween_float_bounds beta x m e l h
  have h2 := inbetween_float_bounds beta x m' e l' h'
  have hm1 := lt_F2R beta e m (m' + 1) (lt_of_le_of_lt h1.1 h2.2)
  have hm2 := lt_F2R beta e m' (m + 1) (lt_of_le_of_lt h2.1 h1.2)
  have hm : m = m' := by omega
  subst m'
  exact ⟨rfl, inbetween_unique _ _ x l l' h h'⟩

end Flocq.Calc.Bracket
