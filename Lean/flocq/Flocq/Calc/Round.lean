import Flocq.Calc.Bracket
import Flocq.Core.Generic_fmt
import Flocq.Core.Round_NE

/-! Rounding decisions and interval-to-rounding correctness from `Calc/Round.v`. -/
namespace Flocq.Calc.Round

open Flocq.Calc.Bracket
open Flocq.Core.Zaux Flocq.Core.Raux Flocq.Core.Defs Flocq.Core.Generic_fmt
open Flocq.Core.Round_NE
open Coq.Floats.SpecFloat (cond_Zopp)

def cond_incr (b : Bool) (m : Int) : Int := if b then m + 1 else m

theorem le_cond_incr_le (b : Bool) (m : Int) : m ≤ cond_incr b m ∧ cond_incr b m ≤ m + 1 := by
  cases b <;> simp only [cond_incr, Bool.false_eq_true, ↓reduceIte] <;> omega

def round_sign_DN (s : Bool) : location → Bool
  | loc_Exact => false
  | _ => s

def round_UP : location → Bool
  | loc_Exact => false
  | _ => true

def round_sign_UP (s : Bool) : location → Bool
  | loc_Exact => false
  | _ => !s

def round_ZR (s : Bool) : location → Bool
  | loc_Exact => false
  | _ => s

def round_N (p : Bool) : location → Bool
  | loc_Exact | loc_Inexact .lt => false
  | loc_Inexact .eq => p
  | loc_Inexact .gt => true

theorem inbetween_int_DN (x : Real) (m : Int) (l : location)
    (h : inbetween_int m x l) : Zfloor x = m :=
  Zfloor_imp m x (inbetween_bounds _ _ (by push_cast; linarith) x l h)

theorem inbetween_int_UP (x : Real) (m : Int) (l : location)
    (h : inbetween_int m x l) : Zceil x = cond_incr (round_UP l) m := by
  cases h with
  | inbetween_Exact hx => rw [hx]; exact Zceil_IZR m
  | inbetween_Inexact c hx _ =>
    change Zceil x = m + 1
    apply Zceil_imp
    simpa only [add_sub_cancel_right] using And.intro hx.1 hx.2.le

theorem inbetween_int_ZR (x : Real) (m : Int) (l : location)
    (h : inbetween_int m x l) : Ztrunc x = cond_incr (round_ZR (decide (m < 0)) l) m := by
  have hd := inbetween_int_DN x m l h
  have hu := inbetween_int_UP x m l h
  cases h with
  | inbetween_Exact hx => rw [hx]; exact Ztrunc_IZR m
  | inbetween_Inexact c hx _ =>
    by_cases hm : m < 0
    · have hm' : (m + 1 : Real) ≤ 0 := by exact_mod_cast (show m + 1 ≤ 0 by omega)
      have hx' : x ≤ 0 := by push_cast at hx; linarith [hx.2]
      simpa only [Ztrunc_ceil x hx', round_ZR, decide_eq_true hm] using hu
    · have hm' : (0 : Real) ≤ m := by exact_mod_cast le_of_not_gt hm
      have hx' : 0 ≤ x := le_trans hm' hx.1.le
      simpa only [Ztrunc_floor x hx', round_ZR, decide_eq_false hm, cond_incr,
        Bool.false_eq_true, ↓reduceIte] using hd

theorem inbetween_int_DN_sign (x : Real) (m : Int) (l : location)
    (h : inbetween_int m |x| l) :
    Zfloor x = cond_Zopp (Rlt_bool x 0) (cond_incr (round_sign_DN (Rlt_bool x 0) l) m) := by
  by_cases hx : x < 0
  · rw [Rlt_bool_true x 0 hx]
    have hu := inbetween_int_UP |x| m l h
    rw [abs_of_neg hx] at hu
    have hc : Zfloor x = -(cond_incr (round_UP l) m) := by
      rw [← hu]
      change Int.floor x = -Int.ceil (-x)
      rw [Int.ceil_neg, neg_neg]
    simpa only [cond_Zopp, ↓reduceIte, show round_sign_DN true l = round_UP l by cases l <;> rfl]
      using hc
  · rw [Rlt_bool_false x 0 (le_of_not_gt hx)]
    have hd := inbetween_int_DN |x| m l h
    rw [abs_of_nonneg (le_of_not_gt hx)] at hd
    cases l <;> simpa only [cond_Zopp, round_sign_DN, cond_incr, Bool.false_eq_true,
      ↓reduceIte] using hd

theorem inbetween_int_UP_sign (x : Real) (m : Int) (l : location)
    (h : inbetween_int m |x| l) :
    Zceil x = cond_Zopp (Rlt_bool x 0) (cond_incr (round_sign_UP (Rlt_bool x 0) l) m) := by
  by_cases hx : x < 0
  · rw [Rlt_bool_true x 0 hx]
    have hd := inbetween_int_DN |x| m l h
    rw [abs_of_neg hx] at hd
    have hc : Zceil x = -m := by
      rw [← hd]
      change Int.ceil x = -Int.floor (-x)
      rw [Int.floor_neg, neg_neg]
    cases l <;> simpa only [cond_Zopp, round_sign_UP, cond_incr, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte] using hc
  · rw [Rlt_bool_false x 0 (le_of_not_gt hx)]
    have hu := inbetween_int_UP |x| m l h
    rw [abs_of_nonneg (le_of_not_gt hx)] at hu
    simpa only [cond_Zopp, Bool.false_eq_true, ↓reduceIte,
      show round_sign_UP false l = round_UP l by cases l <;> rfl] using hu

theorem inbetween_int_ZR_sign (x : Real) (m : Int) (l : location)
    (h : inbetween_int m |x| l) : Ztrunc x = cond_Zopp (Rlt_bool x 0) m := by
  by_cases hx : x < 0
  · rw [Rlt_bool_true x 0 hx, Ztrunc_ceil x hx.le]
    have hd := inbetween_int_DN |x| m l h
    rw [abs_of_neg hx] at hd
    change Int.ceil x = -m
    rw [← hd]
    change Int.ceil x = -Int.floor (-x)
    rw [Int.floor_neg, neg_neg]
  · rw [Rlt_bool_false x 0 (le_of_not_gt hx), Ztrunc_floor x (le_of_not_gt hx)]
    simpa only [abs_of_nonneg (le_of_not_gt hx)] using inbetween_int_DN |x| m l h

theorem inbetween_int_N (choice : Int → Bool) (x : Real) (m : Int) (l : location)
    (h : inbetween_int m x l) :
    Znearest choice x = cond_incr (round_N (choice m) l) m := by
  have hd := inbetween_int_DN x m l h
  have hu := inbetween_int_UP x m l h
  cases h with
  | inbetween_Exact hx =>
    subst x
    simp only [Znearest, Zfloor_IZR, sub_self, show (0 : Real) < 1 / 2 by norm_num,
      ↓reduceIte, round_N, cond_incr, Bool.false_eq_true]
  | inbetween_Inexact c hx hc =>
    unfold Znearest
    rw [hd, hu]
    cases c with
    | lt =>
      have hh := Rcompare_Lt_inv _ _ hc
      have hh' : x - (m : Real) < 1 / 2 := by push_cast at hh; linarith
      simp only [hh', ↓reduceIte, round_N, cond_incr, Bool.false_eq_true]
    | eq =>
      have hh := Rcompare_Eq_inv _ _ hc
      have hh' : x - (m : Real) = 1 / 2 := by push_cast at hh; linarith
      simp only [hh', lt_self_iff_false, ↓reduceIte, round_N, cond_incr, round_UP]
    | gt =>
      have hh := Rcompare_Gt_inv _ _ hc
      have hh' : (1 : Real) / 2 < x - m := by push_cast at hh; linarith
      simp only [not_lt_of_gt hh', hh', ↓reduceIte, round_N, cond_incr, round_UP]

theorem inbetween_int_N_sign (choice : Int → Bool) (x : Real) (m : Int) (l : location)
    (h : inbetween_int m |x| l) :
    Znearest choice x = cond_Zopp (Rlt_bool x 0)
      (cond_incr (round_N (if Rlt_bool x 0 then !(choice (-(m + 1))) else choice m) l) m) := by
  by_cases hx : x < 0
  · rw [Rlt_bool_true x 0 hx]
    simp only [↓reduceIte, cond_Zopp]
    rw [abs_of_neg hx] at h
    cases h with
    | inbetween_Exact hm =>
      have he : x = ((-m : Int) : Real) := by push_cast; linarith
      have hr := inbetween_int_N choice x (-m) loc_Exact (inbetween_Exact _ _ _ he)
      simpa only [round_N, cond_incr, Bool.false_eq_true, ↓reduceIte] using hr
    | inbetween_Inexact c hm hc =>
      have hn : inbetween_int (-(m + 1)) x (loc_Inexact c.swap) := by
        apply inbetween_Inexact
        · push_cast at hm ⊢
          constructor <;> linarith [hm.1, hm.2]
        · cases c with
          | lt =>
            apply Rcompare_Gt
            have hh := Rcompare_Lt_inv _ _ hc
            push_cast at hh ⊢
            linarith
          | eq =>
            apply Rcompare_Eq
            have hh := Rcompare_Eq_inv _ _ hc
            push_cast at hh ⊢
            linarith
          | gt =>
            apply Rcompare_Lt
            have hh := Rcompare_Gt_inv _ _ hc
            push_cast at hh ⊢
            linarith
      rw [inbetween_int_N choice x (-(m + 1)) _ hn]
      cases c <;> cases choice (-(m + 1)) <;> simp only [Ordering.swap, round_N,
        cond_incr, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;> omega
  · rw [Rlt_bool_false x 0 (le_of_not_gt hx)]
    simpa only [cond_Zopp, Bool.false_eq_true, ↓reduceIte,
      abs_of_nonneg (le_of_not_gt hx)] using inbetween_int_N choice |x| m l h

theorem inbetween_int_NE (x : Real) (m : Int) (l : location)
    (h : inbetween_int m x l) :
    ZnearestE x = cond_incr (round_N (!decide (m % 2 = 0)) l) m := by
  simpa [ZnearestE, bne_iff_ne] using inbetween_int_N (fun n => decide (n % 2 ≠ 0)) x m l h

theorem inbetween_int_NE_sign (x : Real) (m : Int) (l : location)
    (h : inbetween_int m |x| l) :
    ZnearestE x = cond_Zopp (Rlt_bool x 0) (cond_incr (round_N (!decide (m % 2 = 0)) l) m) := by
  have hp : (!decide ((-(m + 1)) % 2 ≠ 0)) = !decide (m % 2 = 0) := by
    by_cases hm : m % 2 = 0 <;> simp only [decide_not, Bool.not_not, hm, decide_true,
      decide_false, Bool.not_true, Bool.not_false] <;> simp_all <;> omega
  have hr := inbetween_int_N_sign (fun n => decide (n % 2 ≠ 0)) x m l h
  dsimp only at hr
  rw [hp] at hr
  simpa [ZnearestE, bne_iff_ne] using hr

theorem inbetween_int_NA (x : Real) (m : Int) (l : location)
    (h : inbetween_int m x l) :
    ZnearestA x = cond_incr (round_N (decide (0 ≤ m)) l) m :=
  inbetween_int_N (fun n => decide (0 ≤ n)) x m l h

theorem inbetween_int_NA_sign (x : Real) (m : Int) (l : location)
    (h : inbetween_int m |x| l) :
    ZnearestA x = cond_Zopp (Rlt_bool x 0) (cond_incr (round_N true l) m) := by
  have hb := (inbetween_bounds _ _ (by push_cast; linarith) |x| l h).2
  have hm : 0 ≤ m := by
    have hh : (0 : Real) < (m + 1 : Int) := lt_of_le_of_lt (abs_nonneg x) hb
    have : (0 : Int) < m + 1 := by exact_mod_cast hh
    omega
  have hn : ¬0 ≤ -(m + 1) := by omega
  simpa only [decide_eq_true hm, decide_eq_false hn, Bool.not_false, ite_self]
    using inbetween_int_N_sign (fun n => decide (0 ≤ n)) x m l h

section FloatRound

variable (beta : radix) (fexp : Int → Int)

theorem inbetween_float_round (rnd : Real → Int) (choice : Int → location → Int)
    (hc : ∀ x m l, inbetween_int m x l → rnd x = choice m l)
    (x : Real) (m : Int) (l : location) :
    let e := cexp beta fexp x
    inbetween_float beta m e x l → round beta fexp rnd x = F2R (Float beta (choice m l) e) := by
  intro e h
  have hs : inbetween_int m (scaled_mantissa beta fexp x) l := by
    apply inbetween_mult_reg _ _ _ l (bpow beta e) (bpow_gt_0 beta e)
    rw [scaled_mantissa_mult_bpow]
    exact h
  change F2R (Float beta (rnd (scaled_mantissa beta fexp x)) e) = _
  rw [hc _ _ _ hs]

theorem inbetween_float_round_sign (rnd : Real → Int) (choice : Bool → Int → location → Int)
    (hc : ∀ x m l, inbetween_int m |x| l →
      rnd x = cond_Zopp (Rlt_bool x 0) (choice (Rlt_bool x 0) m l))
    (x : Real) (m : Int) (l : location) :
    let e := cexp beta fexp x
    inbetween_float beta m e |x| l →
      round beta fexp rnd x = F2R (Float beta
        (cond_Zopp (Rlt_bool x 0) (choice (Rlt_bool x 0) m l)) e) := by
  intro e h
  have hs : inbetween_int m |scaled_mantissa beta fexp x| l := by
    apply inbetween_mult_reg _ _ _ l (bpow beta e) (bpow_gt_0 beta e)
    rw [show |scaled_mantissa beta fexp x| * bpow beta e = |x| by
      rw [← abs_of_pos (bpow_gt_0 beta e), ← abs_mul, scaled_mantissa_mult_bpow]]
    exact h
  have hsign : Rlt_bool (scaled_mantissa beta fexp x) 0 = Rlt_bool x 0 := by
    by_cases hx : x < 0
    · rw [Rlt_bool_true x 0 hx]
      exact Rlt_bool_true _ 0 (mul_neg_of_neg_of_pos hx (bpow_gt_0 beta _))
    · rw [Rlt_bool_false x 0 (le_of_not_gt hx)]
      exact Rlt_bool_false _ 0 (mul_nonneg (le_of_not_gt hx) (bpow_ge_0 beta _))
  change F2R (Float beta (rnd (scaled_mantissa beta fexp x)) e) = _
  rw [hc _ _ _ hs, hsign]

theorem inbetween_float_DN (x : Real) (m : Int) (l : location) :
    let e := cexp beta fexp x
    inbetween_float beta m e x l → round beta fexp Zfloor x = F2R (Float beta m e) :=
  inbetween_float_round beta fexp Zfloor (fun m _ => m) inbetween_int_DN x m l

theorem inbetween_float_DN_sign (x : Real) (m : Int) (l : location) :
    let e := cexp beta fexp x
    inbetween_float beta m e |x| l → round beta fexp Zfloor x =
      F2R (Float beta (cond_Zopp (Rlt_bool x 0)
        (cond_incr (round_sign_DN (Rlt_bool x 0) l) m)) e) :=
  inbetween_float_round_sign beta fexp Zfloor
    (fun s m l => cond_incr (round_sign_DN s l) m) inbetween_int_DN_sign x m l

theorem inbetween_float_UP (x : Real) (m : Int) (l : location) :
    let e := cexp beta fexp x
    inbetween_float beta m e x l → round beta fexp Zceil x =
      F2R (Float beta (cond_incr (round_UP l) m) e) :=
  inbetween_float_round beta fexp Zceil (fun m l => cond_incr (round_UP l) m)
    inbetween_int_UP x m l

theorem inbetween_float_UP_sign (x : Real) (m : Int) (l : location) :
    let e := cexp beta fexp x
    inbetween_float beta m e |x| l → round beta fexp Zceil x =
      F2R (Float beta (cond_Zopp (Rlt_bool x 0)
        (cond_incr (round_sign_UP (Rlt_bool x 0) l) m)) e) :=
  inbetween_float_round_sign beta fexp Zceil
    (fun s m l => cond_incr (round_sign_UP s l) m) inbetween_int_UP_sign x m l

theorem inbetween_float_ZR (x : Real) (m : Int) (l : location) :
    let e := cexp beta fexp x
    inbetween_float beta m e x l → round beta fexp Ztrunc x =
      F2R (Float beta (cond_incr (round_ZR (decide (m < 0)) l) m) e) :=
  inbetween_float_round beta fexp Ztrunc (fun m l => cond_incr (round_ZR (decide (m < 0)) l) m)
    inbetween_int_ZR x m l

theorem inbetween_float_ZR_sign (x : Real) (m : Int) (l : location) :
    let e := cexp beta fexp x
    inbetween_float beta m e |x| l → round beta fexp Ztrunc x =
      F2R (Float beta (cond_Zopp (Rlt_bool x 0) m) e) :=
  inbetween_float_round_sign beta fexp Ztrunc (fun _ m _ => m) inbetween_int_ZR_sign x m l

theorem inbetween_float_NE (x : Real) (m : Int) (l : location) :
    let e := cexp beta fexp x
    inbetween_float beta m e x l → round beta fexp ZnearestE x =
      F2R (Float beta (cond_incr (round_N (!decide (m % 2 = 0)) l) m) e) :=
  inbetween_float_round beta fexp ZnearestE (fun m l => cond_incr (round_N (!decide (m % 2 = 0)) l) m)
    inbetween_int_NE x m l

theorem inbetween_float_NE_sign (x : Real) (m : Int) (l : location) :
    let e := cexp beta fexp x
    inbetween_float beta m e |x| l → round beta fexp ZnearestE x =
      F2R (Float beta (cond_Zopp (Rlt_bool x 0) (cond_incr (round_N (!decide (m % 2 = 0)) l) m)) e) :=
  inbetween_float_round_sign beta fexp ZnearestE
    (fun _ m l => cond_incr (round_N (!decide (m % 2 = 0)) l) m) inbetween_int_NE_sign x m l

theorem inbetween_float_NA (x : Real) (m : Int) (l : location) :
    let e := cexp beta fexp x
    inbetween_float beta m e x l → round beta fexp ZnearestA x =
      F2R (Float beta (cond_incr (round_N (decide (0 ≤ m)) l) m) e) :=
  inbetween_float_round beta fexp ZnearestA (fun m l => cond_incr (round_N (decide (0 ≤ m)) l) m)
    inbetween_int_NA x m l

theorem inbetween_float_NA_sign (x : Real) (m : Int) (l : location) :
    let e := cexp beta fexp x
    inbetween_float beta m e |x| l → round beta fexp ZnearestA x =
      F2R (Float beta (cond_Zopp (Rlt_bool x 0) (cond_incr (round_N true l) m)) e) :=
  inbetween_float_round_sign beta fexp ZnearestA
    (fun _ m l => cond_incr (round_N true l) m) inbetween_int_NA_sign x m l

end FloatRound

end Flocq.Calc.Round
