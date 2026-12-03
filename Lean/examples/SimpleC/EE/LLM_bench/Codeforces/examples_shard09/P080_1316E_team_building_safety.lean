import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_mask_update
import Mathlib.Tactic.IntervalCases
import AUXLib.IntAuto
namespace CF09P080
open AUXLib
noncomputable section

theorem shift_one_pow (p:Int) (hp:0≤p) : Z.shiftl 1 p=Z.pow 2 p := by
  cases p with
  | negSucc p => omega
  | ofNat p => change (1:Int)<<<p=(2:Int)^p; rw [Int.shiftLeft_eq,one_mul]

theorem power_bounds {p:Int} (hp:0≤p ∧ p≤7) : 1≤Z.pow 2 p ∧ Z.pow 2 p≤128 := by
  rcases hp with ⟨hlo,hhi⟩
  interval_cases p <;> decide

theorem full_bounds {p:Int} (hp:1≤p ∧ p≤7) : 2≤Z.shiftl 1 p ∧ Z.shiftl 1 p≤128 := by
  rcases hp with ⟨hlo,hhi⟩
  interval_cases p <;> decide

theorem shift_remaining_bounds {v:Int} (hv:0≤v ∧ v<128) : 0≤Z.shiftr v 1 ∧ Z.shiftr v 1<128 := by
  rw [shift_right v 1 (by omega),Int.shiftRight_eq_div_pow]
  norm_num
  omega

theorem land_pow (mask role:Int) (hr:0≤role) :
    Z.land mask (Z.pow 2 role)=if Z.testbit mask role then Z.pow 2 role else 0 := by
  apply nonneg_bits_ext (Z_land_range_lo_r _ _ (le_of_lt (pow_positive role hr)))
    (by split <;> first | exact le_of_lt (pow_positive role hr) | omega)
  intro j hj
  rw [Z.land_spec,bit_pow hr hj]
  by_cases he:role=j
  · subst role
    simp only [decide_true,Bool.and_true]
    cases hb:Z.testbit mask j <;> simp [hb,bit_pow hj hj,testbit_zero]
  · simp only [he,decide_false,Bool.and_false]
    cases hb:Z.testbit mask role <;> simp [hb,bit_pow hr hj,he,testbit_zero]

theorem land_pow_zero {mask role:Int} (hr:0≤role) (h:Z.land mask (Z.pow 2 role)=0) : Z.testbit mask role=false := by
  rw [land_pow mask role hr] at h
  have hp:=pow_positive role hr
  cases hb:Z.testbit mask role <;> simp only [hb,ite_true,ite_false] at h ⊢ <;> omega

theorem land_pow_nonzero {mask role:Int} (hr:0≤role) (h:Z.land mask (Z.pow 2 role)≠0) : Z.testbit mask role=true := by
  rw [land_pow mask role hr] at h
  cases hb:Z.testbit mask role <;> simp only [hb,ite_true,ite_false] at h ⊢ <;> contradiction
end
end CF09P080
