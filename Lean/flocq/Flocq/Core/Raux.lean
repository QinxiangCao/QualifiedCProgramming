import Flocq.Core.Zaux
import Coq.Floats.SpecFloat
import Mathlib.Data.Int.Log
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Flocq.Core.Raux

open Flocq.Core.Zaux

/-! Lean migration of the real helpers reached from `flocq/src/Core/Raux.v`. -/

inductive Rcompare_prop : Real → Real → Ordering → Prop where
  | Rcompare_Lt_ (x y : Real) : x < y → Rcompare_prop x y .lt
  | Rcompare_Eq_ (x y : Real) : x = y → Rcompare_prop x y .eq
  | Rcompare_Gt_ (x y : Real) : y < x → Rcompare_prop x y .gt

export Rcompare_prop (Rcompare_Lt_ Rcompare_Eq_ Rcompare_Gt_)

-- A checked opaque witness preserves Coq's Global Opaque Rcompare boundary.
private noncomputable opaque compareWitness (x y : Real) :
    {c : Ordering // Rcompare_prop x y c} := by
  classical
  exact if h : x < y then ⟨.lt, Rcompare_Lt_ x y h⟩
    else if h' : x = y then ⟨.eq, Rcompare_Eq_ x y h'⟩
    else ⟨.gt, Rcompare_Gt_ x y (lt_of_le_of_ne (le_of_not_gt h) (Ne.symm h'))⟩

noncomputable def Rcompare (x y : Real) : Ordering := (compareWitness x y).val

theorem Rcompare_spec (x y : Real) : Rcompare_prop x y (Rcompare x y) :=
  (compareWitness x y).property

theorem Rcompare_Lt (x y : Real) (h : x < y) : Rcompare x y = .lt := by
  have hs := Rcompare_spec x y
  generalize Rcompare x y = c at hs ⊢
  cases hs <;> first | rfl | exfalso; linarith

theorem Rcompare_Lt_inv (x y : Real) (h : Rcompare x y = .lt) : x < y := by
  have hs := Rcompare_spec x y
  generalize Rcompare x y = c at hs h
  cases hs <;> simp_all

theorem Rcompare_not_Lt (x y : Real) (h : y ≤ x) : Rcompare x y ≠ .lt :=
  fun h' => (not_lt_of_ge h) (Rcompare_Lt_inv x y h')

theorem Rcompare_not_Lt_inv (x y : Real) (h : Rcompare x y ≠ .lt) : y ≤ x :=
  le_of_not_gt (fun h' => h (Rcompare_Lt x y h'))

theorem Rcompare_Eq (x y : Real) (h : x = y) : Rcompare x y = .eq := by
  have hs := Rcompare_spec x y
  generalize Rcompare x y = c at hs ⊢
  cases hs <;> first | rfl | exfalso; linarith

theorem Rcompare_Eq_inv (x y : Real) (h : Rcompare x y = .eq) : x = y := by
  have hs := Rcompare_spec x y
  generalize Rcompare x y = c at hs h
  cases hs <;> simp_all

theorem Rcompare_Gt (x y : Real) (h : y < x) : Rcompare x y = .gt := by
  have hs := Rcompare_spec x y
  generalize Rcompare x y = c at hs ⊢
  cases hs <;> first | rfl | exfalso; linarith

theorem Rcompare_Gt_inv (x y : Real) (h : Rcompare x y = .gt) : y < x := by
  have hs := Rcompare_spec x y
  generalize Rcompare x y = c at hs h
  cases hs <;> simp_all

theorem Rcompare_not_Gt (x y : Real) (h : x ≤ y) : Rcompare x y ≠ .gt :=
  fun h' => (not_lt_of_ge h) (Rcompare_Gt_inv x y h')

theorem Rcompare_not_Gt_inv (x y : Real) (h : Rcompare x y ≠ .gt) : x ≤ y :=
  le_of_not_gt (fun h' => h (Rcompare_Gt x y h'))

theorem Rcompare_sym (x y : Real) : Rcompare x y = (Rcompare y x).swap := by
  have hs := Rcompare_spec y x
  generalize Rcompare y x = c at hs ⊢
  cases hs
  · exact Rcompare_Gt _ _ ‹_›
  · exact Rcompare_Eq _ _ (Eq.symm ‹_›)
  · exact Rcompare_Lt _ _ ‹_›

theorem Rcompare_opp (x y : Real) : Rcompare (-x) (-y) = Rcompare y x := by
  have hs := Rcompare_spec y x
  generalize Rcompare y x = c at hs ⊢
  cases hs
  · apply Rcompare_Lt; linarith
  · apply Rcompare_Eq; linarith
  · apply Rcompare_Gt; linarith

theorem Rcompare_plus_r (z x y : Real) : Rcompare (x + z) (y + z) = Rcompare x y := by
  have hs := Rcompare_spec x y
  generalize Rcompare x y = c at hs ⊢
  cases hs
  · apply Rcompare_Lt; linarith
  · apply Rcompare_Eq; linarith
  · apply Rcompare_Gt; linarith

theorem Rcompare_plus_l (z x y : Real) : Rcompare (z + x) (z + y) = Rcompare x y := by
  simpa only [add_comm z] using Rcompare_plus_r z x y

theorem Rcompare_mult_r (z x y : Real) (hz : 0 < z) :
    Rcompare (x * z) (y * z) = Rcompare x y := by
  have hs := Rcompare_spec x y
  generalize Rcompare x y = c at hs ⊢
  cases hs
  · apply Rcompare_Lt; exact mul_lt_mul_of_pos_right ‹_› hz
  · apply Rcompare_Eq; congr 1
  · apply Rcompare_Gt; exact mul_lt_mul_of_pos_right ‹_› hz

theorem Rcompare_mult_l (z x y : Real) (hz : 0 < z) :
    Rcompare (z * x) (z * y) = Rcompare x y := by
  simpa only [mul_comm z] using Rcompare_mult_r z x y hz

theorem Rcompare_middle (x d u : Real) :
    Rcompare (x - d) (u - x) = Rcompare x ((d + u) / 2) := by
  have hs := Rcompare_spec x ((d + u) / 2)
  generalize Rcompare x ((d + u) / 2) = c at hs ⊢
  cases hs
  · apply Rcompare_Lt; linarith
  · apply Rcompare_Eq; linarith
  · apply Rcompare_Gt; linarith

noncomputable def Rlt_bool (x y : Real) : Bool :=
  match Rcompare x y with | .lt => true | _ => false

inductive Rlt_bool_prop : Real → Real → Bool → Prop where
  | Rlt_bool_true_ (x y : Real) : x < y → Rlt_bool_prop x y true
  | Rlt_bool_false_ (x y : Real) : y ≤ x → Rlt_bool_prop x y false

export Rlt_bool_prop (Rlt_bool_true_ Rlt_bool_false_)

theorem Rlt_bool_spec (x y : Real) : Rlt_bool_prop x y (Rlt_bool x y) := by
  unfold Rlt_bool
  have hs := Rcompare_spec x y
  generalize Rcompare x y = c at hs ⊢
  cases hs
  · exact Rlt_bool_true_ _ _ ‹_›
  · apply Rlt_bool_false_; exact le_of_eq (Eq.symm ‹_›)
  · exact Rlt_bool_false_ _ _ (le_of_lt ‹_›)

theorem Rlt_bool_true (x y : Real) (h : x < y) : Rlt_bool x y = true := by
  unfold Rlt_bool
  rw [Rcompare_Lt x y h]

theorem Rlt_bool_false (x y : Real) (h : y ≤ x) : Rlt_bool x y = false := by
  have hs := Rlt_bool_spec x y
  generalize Rlt_bool x y = b at hs ⊢
  cases hs <;> first | rfl | exfalso; linarith

theorem Rlt_bool_opp (x y : Real) : Rlt_bool (-x) (-y) = Rlt_bool y x := by
  unfold Rlt_bool
  rw [Rcompare_opp]

noncomputable def bpow (beta : radix) (e : Int) : Real :=
  (beta.radix_val : Real) ^ e

theorem bpow_gt_0 (beta : radix) (e : Int) : 0 < bpow beta e :=
  zpow_pos (by exact_mod_cast radix_gt_0 beta) e

theorem bpow_ge_0 (beta : radix) (e : Int) : 0 ≤ bpow beta e :=
  (bpow_gt_0 beta e).le

theorem bpow_plus (beta : radix) (e1 e2 : Int) :
    bpow beta (e1 + e2) = bpow beta e1 * bpow beta e2 :=
  zpow_add₀ (by exact_mod_cast ne_of_gt (radix_gt_0 beta)) e1 e2

theorem bpow_1 (beta : radix) : bpow beta 1 = (beta.radix_val : Real) := by
  simp only [bpow, zpow_one]

theorem bpow_plus_1 (beta : radix) (e : Int) :
    bpow beta (e + 1) = (beta.radix_val : Real) * bpow beta e := by
  rw [bpow_plus, bpow_1, mul_comm]

theorem bpow_opp (beta : radix) (e : Int) : bpow beta (-e) = (bpow beta e)⁻¹ :=
  zpow_neg _ _

theorem bpow_lt (beta : radix) (e1 e2 : Int) (h : e1 < e2) :
    bpow beta e1 < bpow beta e2 :=
  zpow_lt_zpow_right₀ (by exact_mod_cast radix_gt_1 beta) h

theorem bpow_le (beta : radix) (e1 e2 : Int) (h : e1 ≤ e2) :
    bpow beta e1 ≤ bpow beta e2 :=
  (zpow_le_zpow_iff_right₀ (by exact_mod_cast radix_gt_1 beta)).2 h

theorem le_bpow (beta : radix) (e1 e2 : Int) (h : bpow beta e1 ≤ bpow beta e2) :
    e1 ≤ e2 :=
  (zpow_le_zpow_iff_right₀ (by exact_mod_cast radix_gt_1 beta)).1 h

theorem lt_bpow (beta : radix) (e1 e2 : Int) (h : bpow beta e1 < bpow beta e2) :
    e1 < e2 := by
  by_contra hn
  exact (not_le_of_gt h) (bpow_le beta e2 e1 (le_of_not_gt hn))

theorem bpow_inj (beta : radix) (e1 e2 : Int) (h : bpow beta e1 = bpow beta e2) :
    e1 = e2 := le_antisymm (le_bpow beta e1 e2 h.le) (le_bpow beta e2 e1 h.ge)

noncomputable def Zfloor (x : Real) : Int :=
  Int.floor x

noncomputable def Zceil (x : Real) : Int :=
  Int.ceil x

noncomputable def Ztrunc (x : Real) : Int :=
  if x < 0 then Int.ceil x else Int.floor x

theorem Zfloor_lb (x : Real) : (Zfloor x : Real) ≤ x := Int.floor_le x

theorem Zfloor_ub (x : Real) : x < (Zfloor x : Real) + 1 := Int.lt_floor_add_one x

theorem Zfloor_lub (n : Int) (x : Real) (h : (n : Real) ≤ x) : n ≤ Zfloor x :=
  Int.le_floor.mpr h

theorem Zfloor_imp (n : Int) (x : Real) (h : (n : Real) ≤ x ∧ x < ((n + 1 : Int) : Real)) :
    Zfloor x = n := Int.floor_eq_iff.mpr (by simpa only [Int.cast_add, Int.cast_one] using h)

theorem Zfloor_IZR (n : Int) : Zfloor (n : Real) = n := Int.floor_intCast n

theorem Zfloor_le (x y : Real) (h : x ≤ y) : Zfloor x ≤ Zfloor y := Int.floor_mono h

theorem Zceil_ub (x : Real) : x ≤ (Zceil x : Real) := Int.le_ceil x

theorem Zceil_lb (x : Real) : (Zceil x : Real) < x + 1 := Int.ceil_lt_add_one x

theorem Zceil_glb (n : Int) (x : Real) (h : x ≤ (n : Real)) : Zceil x ≤ n :=
  Int.ceil_le.mpr h

theorem Zceil_imp (n : Int) (x : Real) (h : ((n - 1 : Int) : Real) < x ∧ x ≤ (n : Real)) :
    Zceil x = n := Int.ceil_eq_iff.mpr (by simpa only [Int.cast_sub, Int.cast_one] using h)

theorem Zceil_IZR (n : Int) : Zceil (n : Real) = n := Int.ceil_intCast n

theorem Zceil_le (x y : Real) (h : x ≤ y) : Zceil x ≤ Zceil y := Int.ceil_mono h

theorem Zceil_floor_neq (x : Real) (h : (Zfloor x : Real) ≠ x) :
    Zceil x = Zfloor x + 1 := by
  apply Zceil_imp
  constructor
  · simpa only [add_sub_cancel_right] using lt_of_le_of_ne (Zfloor_lb x) h
  · simpa only [Int.cast_add, Int.cast_one] using (Zfloor_ub x).le

theorem Ztrunc_IZR (n : Int) : Ztrunc (n : Real) = n := by
  unfold Ztrunc
  split <;> simp only [Int.ceil_intCast, Int.floor_intCast]

theorem Ztrunc_floor (x : Real) (h : 0 ≤ x) : Ztrunc x = Zfloor x := by
  simp only [Ztrunc, Zfloor, if_neg (not_lt_of_ge h)]

theorem Ztrunc_ceil (x : Real) (h : x ≤ 0) : Ztrunc x = Zceil x := by
  rcases lt_or_eq_of_le h with h | rfl
  · exact if_pos h
  · simpa only [Int.cast_zero] using (Ztrunc_IZR 0).trans (Zceil_IZR 0).symm

theorem Ztrunc_le (x y : Real) (h : x ≤ y) : Ztrunc x ≤ Ztrunc y := by
  by_cases hx : x < 0
  · by_cases hy : y < 0
    · rw [Ztrunc_ceil x hx.le, Ztrunc_ceil y hy.le]
      exact Zceil_le x y h
    · rw [Ztrunc_ceil x hx.le, Ztrunc_floor y (le_of_not_gt hy)]
      exact le_trans (Zceil_glb 0 x (by simpa using hx.le))
        (Zfloor_lub 0 y (by simpa using le_of_not_gt hy))
  · rw [Ztrunc_floor x (le_of_not_gt hx), Ztrunc_floor y (le_trans (le_of_not_gt hx) h)]
    exact Zfloor_le x y h

theorem Ztrunc_opp (x : Real) : Ztrunc (-x) = -(Ztrunc x) := by
  by_cases h : x < 0
  · rw [Ztrunc_ceil x h.le, Ztrunc_floor (-x) (by linarith)]
    exact Int.floor_neg
  · rw [Ztrunc_floor x (le_of_not_gt h), Ztrunc_ceil (-x) (by linarith)]
    exact Int.ceil_neg

theorem Ztrunc_abs (x : Real) : Ztrunc |x| = |Ztrunc x| := by
  by_cases h : 0 ≤ x
  · rw [abs_of_nonneg h, abs_of_nonneg]
    have hz : Ztrunc 0 = 0 := by simpa only [Int.cast_zero] using Ztrunc_IZR 0
    simpa only [hz] using Ztrunc_le 0 x h
  · rw [abs_of_neg (lt_of_not_ge h), Ztrunc_opp, abs_of_nonpos]
    have hz : Ztrunc 0 = 0 := by simpa only [Int.cast_zero] using Ztrunc_IZR 0
    simpa only [hz] using Ztrunc_le x 0 (le_of_lt (lt_of_not_ge h))

theorem Ztrunc_lub (n : Int) (x : Real) (h : (n : Real) ≤ |x|) : n ≤ |Ztrunc x| := by
  rw [← Ztrunc_abs, Ztrunc_floor _ (abs_nonneg x)]
  exact Zfloor_lub n |x| h

structure mag_prop (beta : radix) (x : Real) where
  mag_val : Int
  mag_bound : x ≠ 0 ->
    bpow beta (mag_val - 1) <= |x| /\ |x| < bpow beta mag_val

abbrev Build_mag_prop {beta : radix} {x : Real} (mag_val : Int)
    (h : x ≠ 0 ->
      bpow beta (mag_val - 1) <= |x| /\ |x| < bpow beta mag_val) :
    mag_prop beta x :=
  ⟨mag_val, h⟩

namespace mag_prop

instance : CoeOut (mag_prop beta x) Int := ⟨mag_val⟩

end mag_prop

noncomputable def mag (beta : radix) (x : Real) : mag_prop beta x := by
  by_cases hx : x = 0
  · exact ⟨0, fun h => (h hx).elim⟩
  · let value := Int.log beta.radix_val.toNat |x| + 1
    refine ⟨value, ?_⟩
    intro _
    have hbase : 1 < beta.radix_val.toNat := by
      have hnonneg : 0 <= beta.radix_val := le_of_lt (radix_gt_0 beta)
      rw [← Int.ofNat_lt]
      simpa [Int.toNat_of_nonneg hnonneg] using radix_gt_1 beta
    have habs : 0 < |x| := abs_pos.mpr hx
    have hbase_cast : (beta.radix_val.toNat : Int) = beta.radix_val :=
      Int.toNat_of_nonneg (le_of_lt (radix_gt_0 beta))
    constructor
    · have hlog := (Int.zpow_le_iff_le_log (R := Real) hbase habs).2
          (le_refl (Int.log beta.radix_val.toNat |x|))
      simp only [value, bpow]
      rw [show Int.log beta.radix_val.toNat |x| + 1 - 1 =
        Int.log beta.radix_val.toNat |x| by omega]
      change (beta.radix_val : Real) ^ Int.log beta.radix_val.toNat |x| <= |x|
      rw [← hbase_cast]
      norm_cast at hlog ⊢
    · have hlog := (Int.lt_zpow_iff_log_lt (R := Real) hbase habs).2
          (Int.lt_add_one_iff.mpr (le_refl _))
      simp only [value, bpow]
      change |x| < (beta.radix_val : Real) ^
        (Int.log beta.radix_val.toNat |x| + 1)
      rw [← hbase_cast]
      norm_cast at hlog ⊢

theorem mag_unique (beta : radix) (x : Real) (e : Int)
    (h : bpow beta (e - 1) ≤ |x| ∧ |x| < bpow beta e) : (mag beta x : Int) = e := by
  have hx : x ≠ 0 := by
    intro hx
    have hp := bpow_gt_0 beta (e - 1)
    simp only [hx, abs_zero] at h
    linarith [h.1]
  have hm := (mag beta x).mag_bound hx
  have h1 := lt_bpow beta ((mag beta x : Int) - 1) e (lt_of_le_of_lt hm.1 h.2)
  have h2 := lt_bpow beta (e - 1) (mag beta x) (lt_of_le_of_lt h.1 hm.2)
  omega

theorem mag_opp (beta : radix) (x : Real) : (mag beta (-x) : Int) = (mag beta x : Int) := by
  by_cases hx : x = 0
  · subst x
    exact congrArg (fun t : Real => (mag beta t).mag_val) neg_zero
  · apply mag_unique
    simpa only [abs_neg] using (mag beta x).mag_bound hx

theorem mag_abs (beta : radix) (x : Real) : (mag beta |x| : Int) = (mag beta x : Int) := by
  by_cases hx : x = 0
  · subst x
    exact congrArg (fun t : Real => (mag beta t).mag_val) abs_zero
  · apply mag_unique
    simpa only [abs_abs] using (mag beta x).mag_bound hx

theorem mag_unique_pos (beta : radix) (x : Real) (e : Int)
    (h : bpow beta (e - 1) ≤ x ∧ x < bpow beta e) : (mag beta x : Int) = e := by
  apply mag_unique
  rwa [abs_of_nonneg ((bpow_ge_0 beta (e - 1)).trans h.1)]

def cond_Ropp (b : Bool) (m : Real) : Real := if b then -m else m

theorem IZR_cond_Zopp (b : Bool) (m : Int) :
    (Coq.Floats.SpecFloat.cond_Zopp b m : Real) = cond_Ropp b (m : Real) := by
  cases b <;> simp only [Coq.Floats.SpecFloat.cond_Zopp, cond_Ropp, Bool.false_eq_true,
    ↓reduceIte, Int.cast_neg]

theorem abs_cond_Ropp (b : Bool) (m : Real) : |cond_Ropp b m| = |m| := by
  cases b <;> simp only [cond_Ropp, Bool.false_eq_true, ↓reduceIte, abs_neg]

theorem cond_Ropp_Rlt_bool (m : Real) : cond_Ropp (Rlt_bool m 0) m = |m| := by
  by_cases hm : m < 0
  · rw [Rlt_bool_true _ _ hm, cond_Ropp, if_pos rfl, abs_of_neg hm]
  · rw [Rlt_bool_false _ _ (le_of_not_gt hm), cond_Ropp, if_neg Bool.false_ne_true,
      abs_of_nonneg (le_of_not_gt hm)]

theorem Rlt_bool_cond_Ropp (x : Real) (sx : Bool) (hx : 0 < x) :
    Rlt_bool (cond_Ropp sx x) 0 = sx := by
  cases sx
  · exact Rlt_bool_false _ _ hx.le
  · exact Rlt_bool_true _ _ (neg_neg_of_pos hx)

theorem cond_Ropp_involutive (b : Bool) (x : Real) : cond_Ropp b (cond_Ropp b x) = x := by
  cases b <;> simp only [cond_Ropp, Bool.false_eq_true, ↓reduceIte, neg_neg]

theorem cond_Ropp_inj (b : Bool) (x y : Real)
    (h : cond_Ropp b x = cond_Ropp b y) : x = y := by
  have := congrArg (cond_Ropp b) h
  simpa only [cond_Ropp_involutive] using this

theorem cond_Ropp_mult_l (b : Bool) (x y : Real) :
    cond_Ropp b (x * y) = cond_Ropp b x * y := by
  cases b <;> simp only [cond_Ropp, Bool.false_eq_true, ↓reduceIte, neg_mul]

theorem cond_Ropp_mult_r (b : Bool) (x y : Real) :
    cond_Ropp b (x * y) = x * cond_Ropp b y := by
  cases b <;> simp only [cond_Ropp, Bool.false_eq_true, ↓reduceIte, mul_neg]

theorem cond_Ropp_plus (b : Bool) (x y : Real) :
    cond_Ropp b (x + y) = cond_Ropp b x + cond_Ropp b y := by
  cases b <;> simp only [cond_Ropp, Bool.false_eq_true, ↓reduceIte, neg_add_rev, add_comm]

end Flocq.Core.Raux

namespace Flocq.Core
export Raux (bpow Zfloor Zceil Ztrunc mag_prop Build_mag_prop mag)
end Flocq.Core
