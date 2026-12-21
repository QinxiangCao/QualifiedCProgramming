import AUXLib.NiaCompat
import SimpleC.EE.QCP_demos_human.simple_arith.exgcd_goal

set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

namespace SimpleC.EE.QCP_demos_human.simple_arith.exgcd_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]

open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.QCP_demos_human.simple_arith.exgcd_goal
open scoped SimpleC.SL.SAC

local instance exgcd_proof_manualSacContext : SacContext := ⟨naive_C_Rules⟩

theorem Zabs_triangle (a b : Int) : Zabs (a - b) <= Zabs a + Zabs b := by
  simpa only [Zabs] using Z.abs_sub_le a b

theorem Z_gcd_divide_l (a b : Int) :
    exists a', a = a' * Zgcd a b := by
  simpa only [Zgcd] using Z.gcd_divide_l a b

theorem Z_gcd_divide_r (a b : Int) :
    exists b', b = b' * Zgcd a b := by
  simpa only [Zgcd] using Z.gcd_divide_r a b

theorem Z_abs_quot_rem (a b : Int) (hb : b ≠ 0) :
    Zabs (Z.rem a b) + Zabs (Z.quot a b) * Zabs b = Zabs a := by
  change Z.abs (Z.rem a b) + Z.abs (Z.quot a b) * Z.abs b = Z.abs a
  have habs : Z.abs b ≠ 0 := by
    intro h
    exact hb ((Int.natAbs_eq_zero.mp (Int.ofNat_eq_zero.mp h)))
  have h := Z.quot_rem (Z.abs a) (Z.abs b) habs
  rw [Z.quot_abs a b hb, Z.rem_abs a b hb] at h
  calc
    Z.abs (Z.rem a b) + Z.abs (Z.quot a b) * Z.abs b =
        Z.abs b * Z.abs (Z.quot a b) + Z.abs (Z.rem a b) := by ac_rfl
    _ = Z.abs a := h.symm

theorem Z_gcd_pos_l (a b : Int) (ha : a ≠ 0) : Zgcd a b > 0 := by
  unfold Zgcd Z.gcd
  exact Int.natCast_pos.mpr (Int.gcd_pos_of_ne_zero_left b ha)

theorem Z_gcd_pos_r (a b : Int) (hb : b ≠ 0) : Zgcd a b > 0 := by
  unfold Zgcd Z.gcd
  exact Int.natCast_pos.mpr (Int.gcd_pos_of_ne_zero_right a hb)

theorem exgcd_reduction_pre (a b y : Int) (hb : b ≠ 0)
    (hy : Zabs y <= Z.quot (Zabs b) (Zgcd b (Z.rem a b))) :
    Zabs (Z.quot a b * y) <=
      Zabs (Z.quot a b) * Z.quot (Zabs b) (Zgcd b (Z.rem a b)) := by
  change Z.abs y <= Z.quot (Z.abs b) (Z.gcd b (Z.rem a b)) at hy
  change Z.abs (Z.quot a b * y) <=
    Z.abs (Z.quot a b) * Z.quot (Z.abs b) (Z.gcd b (Z.rem a b))
  rw [Z.abs_mul]
  have hq := Z.abs_nonneg (Z.quot a b)
  nia

theorem exgcd_reduction' (a b x y : Int) (hb : b ≠ 0)
    (hx : Zabs x <= Z.quot (Zabs (Z.rem a b)) (Zgcd b (Z.rem a b)))
    (hy : Zabs y <= Z.quot (Zabs b) (Zgcd b (Z.rem a b))) :
    Zabs x + Zabs (Z.quot a b * y) <=
      Z.quot (Zabs a) (Zgcd b (Z.rem a b)) := by
  change Z.abs x <= Z.quot (Z.abs (Z.rem a b)) (Z.gcd b (Z.rem a b)) at hx
  change Z.abs y <= Z.quot (Z.abs b) (Z.gcd b (Z.rem a b)) at hy
  change Z.abs x + Z.abs (Z.quot a b * y) <=
    Z.quot (Z.abs a) (Z.gcd b (Z.rem a b))
  apply Int.le_trans (Int.add_le_add_right hx _)
  have hpre := exgcd_reduction_pre a b y hb hy
  change Z.abs (Z.quot a b * y) <=
    Z.abs (Z.quot a b) * Z.quot (Z.abs b) (Z.gcd b (Z.rem a b)) at hpre
  apply Int.le_trans (Int.add_le_add_left hpre _)
  have hgcd : Z.gcd b (Z.rem a b) = Z.gcd a b := by
    rw [Z.gcd_comm b (Z.rem a b), Z.gcd_rem a b hb, Z.gcd_comm b a]
  rw [hgcd]
  let g := Z.gcd a b
  change Z.quot (Z.abs (Z.rem a b)) g +
      Z.abs (Z.quot a b) * Z.quot (Z.abs b) g <= Z.quot (Z.abs a) g
  obtain ⟨a', ha'⟩ := Z_gcd_divide_l a b
  obtain ⟨b', hb'⟩ := Z_gcd_divide_r a b
  have hgpos : 0 < g := by
    simpa only [g, Zgcd] using Z_gcd_pos_r a b hb
  have haG : a = a' * g := by simpa only [g, Zgcd] using ha'
  have hbG : b = b' * g := by simpa only [g, Zgcd] using hb'
  have hrem : Z.rem a b = Z.rem a' b' * g := by
    rw [haG, hbG]
    exact Zquot.Zmult_rem_distr_r a' b' g
  have hquot : Z.quot a b = Z.quot a' b' := by
    rw [haG, hbG]
    exact Zquot.Zquot_mult_cancel_r a' b' g (by omega)
  have habsg : Z.abs g = g := (Z.abs_eq_iff g).2 (by omega)
  have hremAbs : Z.abs (Z.rem a b) = Z.abs (Z.rem a' b') * g := by
    rw [hrem, Z.abs_mul, habsg]
  have hbAbs : Z.abs b = Z.abs b' * g := by
    rw [hbG, Z.abs_mul, habsg]
  have hleftRem : Z.quot (Z.abs (Z.rem a b)) g = Z.abs (Z.rem a' b') := by
    rw [hremAbs, Z.quot_mul _ g (by omega)]
  have hleftB : Z.quot (Z.abs b) g = Z.abs b' := by
    rw [hbAbs, Z.quot_mul _ g (by omega)]
  have hsource := Z_abs_quot_rem a b hb
  change Z.abs (Z.rem a b) + Z.abs (Z.quot a b) * Z.abs b = Z.abs a at hsource
  rw [hremAbs, hquot, hbAbs] at hsource
  have hfactor :
      (Z.abs (Z.rem a' b') + Z.abs (Z.quot a' b') * Z.abs b') * g =
        Z.abs a := by
    rw [Int.add_mul, Int.mul_assoc]
    exact hsource
  have hright : Z.quot (Z.abs a) g =
      Z.abs (Z.rem a' b') + Z.abs (Z.quot a' b') * Z.abs b' := by
    rw [← hfactor, Z.quot_mul _ g (by omega)]
  rw [hleftRem, hleftB, hquot, hright]

theorem exgcd_reduction (a b x y : Int) (hb : b ≠ 0)
    (hx : Zabs x <= Z.quot (Zabs (Z.rem a b)) (Zgcd b (Z.rem a b)))
    (hy : Zabs y <= Z.quot (Zabs b) (Zgcd b (Z.rem a b))) :
    Zabs (x - Z.quot a b * y) <=
      Z.quot (Zabs a) (Zgcd b (Z.rem a b)) := by
  change Z.abs x <= Z.quot (Z.abs (Z.rem a b)) (Z.gcd b (Z.rem a b)) at hx
  change Z.abs y <= Z.quot (Z.abs b) (Z.gcd b (Z.rem a b)) at hy
  change Z.abs (x - Z.quot a b * y) <=
    Z.quot (Z.abs a) (Z.gcd b (Z.rem a b))
  exact Int.le_trans (Zabs_triangle x (Z.quot a b * y))
    (exgcd_reduction' a b x y hb hx hy)

private theorem bezout_recompose (a b q r x y g : Int)
    (hdecomp : a = b * q + r) (hbezout : b * x + r * y = g) :
    a * y + b * (x - q * y) = g := by
  rw [hdecomp]
  simp only [Int.add_mul, Int.mul_sub, Int.mul_assoc]
  omega


theorem proof_of_exgcd_return_wit_4 : SimpleC.EE.QCP_demos_human.simple_arith.exgcd_goal.exgcd_return_wit_4 := by
  left
  pre_process
  subst b
  Exists (-1) 0
  entailer!
  · simp only [Zgcd, Zabs] at *
    rw [Z.gcd_0_r]
    rw [SimpleC.SL.CommonAssertion.DerivedPredSig.AutomationHelpers.zabs_of_neg
      a PreH2]
    omega
  · simp only [Zgcd, Zabs] at *
    rw [Z.gcd_0_r]
    exact PreH1

theorem proof_of_exgcd_return_wit_5 : SimpleC.EE.QCP_demos_human.simple_arith.exgcd_goal.exgcd_return_wit_5 := by
  left
  pre_process
  subst b
  Exists 0 0
  entailer!
  · simp only [Zgcd, Zabs] at *
    simp [PreH2, Z.gcd_0_r, Z.abs]
  · simp only [Zgcd, Zabs] at *
    rw [Z.gcd_0_r]
    exact PreH1

theorem proof_of_exgcd_return_wit_6 : SimpleC.EE.QCP_demos_human.simple_arith.exgcd_goal.exgcd_return_wit_6 := by
  left
  pre_process
  subst b
  Exists 1 0
  entailer!
  · simp only [Zgcd, Zabs] at *
    rw [Z.gcd_0_r, (Z.abs_eq_iff a).2 PreH3]
    omega
  · simp only [Zgcd, Zabs] at *
    rw [Z.gcd_0_r]
    exact PreH1

theorem proof_of_exgcd_return_wit_1 : SimpleC.EE.QCP_demos_human.simple_arith.exgcd_goal.exgcd_return_wit_1 := by
  left
  pre_process
  Exists y_v (x_v - Z.quot a b * y_v)
  simp only [Zgcd] at *
  rw [Z.gcd_comm a b, ← Z.gcd_rem a b PreH6,
    Z.gcd_comm (Z.rem a b) b]
  entailer!

theorem proof_of_exgcd_return_wit_2 : SimpleC.EE.QCP_demos_human.simple_arith.exgcd_goal.exgcd_return_wit_2 := by
  left
  pre_process
  Exists y_v (x_v - Z.quot a b * y_v)
  subst x_v
  simp only [Zgcd, Zabs] at *
  rw [Z.gcd_comm a b, ← Z.gcd_rem a b PreH7,
    Z.gcd_comm (Z.rem a b) b]
  have hgcd : Z.gcd b (Z.rem a b) = Z.abs (Z.rem a b) := by
    rw [Z.gcd_comm]
    rw [← Z.gcd_rem b (Z.rem a b) (by omega), PreH4]
    exact Z.gcd_0_l (Z.rem a b)
  have hretval : retval = Z.abs (Z.rem a b) := PreH1.trans hgcd
  have hbezout : b * 0 + Z.rem a b * y_v =
      Z.abs (Z.rem a b) := PreH2.trans hgcd
  rw [hgcd] at *
  entailer!
  · rw [Int.zero_sub, Z.abs_neg, Z.abs_mul]
    apply Int.le_trans (b := Z.abs (Z.quot a b))
    · have hquotNonneg := Z.abs_nonneg (Z.quot a b)
      have hyNonneg := Z.abs_nonneg y_v
      nia
    · have hrem := Z.rem_bound_abs a b PreH7
      rw [← Z.quot_abs a b PreH7]
      apply Z.quot_le_compat_l
      · exact Z.abs_nonneg a
      · unfold Z.abs
        exact Int.natCast_pos.mpr (Int.natAbs_pos.mpr PreH3)
      · omega
  · apply Int.le_trans (b := Z.quot (Z.abs b) (Z.abs b))
    · rw [Z.quot_same]
      · exact PreH6
      · unfold Z.abs
        exact Int.ofNat_ne_zero.mpr (Int.natAbs_ne_zero.mpr PreH7)
    · have hrem := Z.rem_bound_abs a b PreH7
      apply Z.quot_le_compat_l
      · exact Z.abs_nonneg b
      · unfold Z.abs
        exact Int.natCast_pos.mpr (Int.natAbs_pos.mpr PreH3)
      · omega
  · have hquot := Z.quot_rem a b PreH7
    exact bezout_recompose a b (Z.quot a b)
      (Z.rem a b) 0 y_v (Z.abs (Z.rem a b))
      hquot hbezout

theorem proof_of_exgcd_return_wit_3 : SimpleC.EE.QCP_demos_human.simple_arith.exgcd_goal.exgcd_return_wit_3 := by
  left
  pre_process
  Exists y_v (x_v - Z.quot a b * y_v)
  simp only [Zgcd, Zabs] at *
  rw [Z.gcd_comm a b, ← Z.gcd_rem a b PreH7,
    Z.gcd_comm (Z.rem a b) b]
  entailer!
  · exact exgcd_reduction a b x_v y_v PreH7 PreH5 PreH6
  · have hquot := Z.quot_rem a b PreH7
    exact bezout_recompose a b (Z.quot a b)
      (Z.rem a b) x_v y_v
      (Z.gcd b (Z.rem a b)) hquot PreH2

theorem proof_of_exgcd_safety_wit_15 : SimpleC.EE.QCP_demos_human.simple_arith.exgcd_goal.exgcd_safety_wit_15 := by
  left
  pre_process
  have hproduct : Zabs (Z.quot a b * y_v) <= 2147483647 := by
    change Z.abs (Z.quot a b * y_v) <= 2147483647
    rw [Z.abs_mul]
    rw [← Z.quot_abs a b PreH7]
    have hbpos : 0 < Z.abs b := by
      unfold Z.abs
      exact Int.natCast_pos.mpr (Int.natAbs_pos.mpr PreH7)
    have habound : Z.abs a <= 2147483647 := by
      apply (Z.abs_le_iff a 2147483647).2
      constructor
      · simp only [INT_MIN] at PreH8
        omega
      · simpa only [INT_MAX] using PreH9
    have hbOne : (1 : Int) <= Z.abs b := by omega
    have hscale : (2147483647 : Int) <= Z.abs b * 2147483647 := by
      have h := Int.mul_le_mul_of_nonneg_right hbOne
        (by omega : (0 : Int) <= 2147483647)
      simpa using h
    have hquot := Z.quot_le_upper_bound (Z.abs a) (Z.abs b) 2147483647
      hbpos (Int.le_trans habound hscale)
    have hquotNonneg := Z.quot_pos (Z.abs a) (Z.abs b)
      (Z.abs_nonneg a) hbpos
    have hyNonneg := Z.abs_nonneg y_v
    nia
  entailer!

theorem proof_of_exgcd_safety_wit_16 : SimpleC.EE.QCP_demos_human.simple_arith.exgcd_goal.exgcd_safety_wit_16 := by
  left
  pre_process
  have hproduct : Zabs (Z.quot a b * y_v) <= 2147483647 := by
    change Z.abs (Z.quot a b * y_v) <= 2147483647
    rw [Z.abs_mul]
    rw [← Z.quot_abs a b PreH7]
    have hbpos : 0 < Z.abs b := by
      unfold Z.abs
      exact Int.natCast_pos.mpr (Int.natAbs_pos.mpr PreH7)
    have habound : Z.abs a <= 2147483647 := by
      apply (Z.abs_le_iff a 2147483647).2
      constructor
      · simp only [INT_MIN] at PreH8
        omega
      · simpa only [INT_MAX] using PreH9
    have hbOne : (1 : Int) <= Z.abs b := by omega
    have hscale : (2147483647 : Int) <= Z.abs b * 2147483647 := by
      have h := Int.mul_le_mul_of_nonneg_right hbOne
        (by omega : (0 : Int) <= 2147483647)
      simpa using h
    have hquot := Z.quot_le_upper_bound (Z.abs a) (Z.abs b) 2147483647
      hbpos (Int.le_trans habound hscale)
    have hquotNonneg := Z.quot_pos (Z.abs a) (Z.abs b)
      (Z.abs_nonneg a) hbpos
    have hyNonneg := Z.abs_nonneg y_v
    nia
  entailer!

theorem proof_of_exgcd_safety_wit_18 : SimpleC.EE.QCP_demos_human.simple_arith.exgcd_goal.exgcd_safety_wit_18 := by
  left
  pre_process
  have hreduce := exgcd_reduction a b x_v y_v
    PreH7 PreH5 PreH6
  have hgcd : Zgcd b (Z.rem a b) >= 1 := by
    have := Z_gcd_pos_l b (Z.rem a b) PreH7
    omega
  have hbound : Z.quot (Zabs a) (Zgcd b (Z.rem a b)) <=
      2147483647 := by
    have habound : Zabs a <= 2147483647 := by
      change Z.abs a <= 2147483647
      apply (Z.abs_le_iff a 2147483647).2
      constructor
      · simp only [INT_MIN] at PreH8
        omega
      · simpa only [INT_MAX] using PreH9
    have hscale : (2147483647 : Int) <=
        Zgcd b (Z.rem a b) * 2147483647 := by
      have h := Int.mul_le_mul_of_nonneg_right hgcd (by omega : (0 : Int) <= 2147483647)
      simpa using h
    apply Z.quot_le_upper_bound
    · omega
    · omega
  have hresultAbs :
      Z.abs (x_v - Z.quot a b * y_v) <= 2147483647 := by
    exact Int.le_trans hreduce hbound
  entailer!

theorem proof_of_exgcd_safety_wit_19 : SimpleC.EE.QCP_demos_human.simple_arith.exgcd_goal.exgcd_safety_wit_19 := by
  left
  pre_process
  have hreduce := exgcd_reduction' a b x_v y_v
    PreH7 PreH5 PreH6
  have hgcd : Zgcd b (Z.rem a b) >= 1 := by
    have := Z_gcd_pos_l b (Z.rem a b) PreH7
    omega
  have hbound : Z.quot (Zabs a) (Zgcd b (Z.rem a b)) <=
      2147483647 := by
    have habound : Zabs a <= 2147483647 := by
      change Z.abs a <= 2147483647
      apply (Z.abs_le_iff a 2147483647).2
      constructor
      · simp only [INT_MIN] at PreH8
        omega
      · simpa only [INT_MAX] using PreH9
    have hscale : (2147483647 : Int) <=
        Zgcd b (Z.rem a b) * 2147483647 := by
      have h := Int.mul_le_mul_of_nonneg_right hgcd (by omega : (0 : Int) <= 2147483647)
      simpa using h
    apply Z.quot_le_upper_bound
    · omega
    · omega
  have hproduct : Zabs (Z.quot a b * y_v) <=
      Zabs x_v + Zabs (Z.quot a b * y_v) := by
    change Z.abs (Z.quot a b * y_v) <=
      Z.abs x_v + Z.abs (Z.quot a b * y_v)
    have hxNonneg := Z.abs_nonneg x_v
    omega
  have hproductAbs : Z.abs (Z.quot a b * y_v) <= 2147483647 := by
    exact Int.le_trans hproduct (Int.le_trans hreduce hbound)
  entailer!

theorem proof_of_exgcd_Proof_entail_Inter : SimpleC.EE.QCP_demos_human.simple_arith.exgcd_goal.exgcd_Proof_entail_Inter := by
  pre_process
  entailer!
  Intros_r ret
  apply SimpleC.SL.CommonAssertion.DerivedPredSig.Automation.apply_sepcon_adjoint_rule
  entailer!
  repeat' apply Automation.orp_elim
  · Intros xv yv
    Exists xv yv
    entailer!
  · Intros xv yv
    Exists xv yv
    entailer!
  · Intros xv yv
    Exists xv yv
    entailer!

theorem proof_of_exgcd_partial_solve_wit_4_pure : SimpleC.EE.QCP_demos_human.simple_arith.exgcd_goal.exgcd_partial_solve_wit_4_pure := by
  pre_process
  have hrem := Z.rem_bound_abs a b PreH1
  entailer!

end SimpleC.EE.QCP_demos_human.simple_arith.exgcd_proof_manual
