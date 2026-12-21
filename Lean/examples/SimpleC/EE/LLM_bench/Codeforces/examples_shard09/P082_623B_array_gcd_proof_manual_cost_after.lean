import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_cost_bounds
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_storage
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_factor_steps
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_proof_auto

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
set_option Elab.async false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]



open AUXLib CF09P082 SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC SimpleC.SL.SAC
local instance cost_after_SacContext : SacContext := ⟨naive_C_Rules⟩
local instance cost_after_SacArchContext : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance cost_after_SacEndianContext : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩

theorem proof_of_cost_for_prime_entail_wit_7_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_7_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_7_1
  left
  intro values arr n a b p i v cost keep cutFresh cutAfterKeep after PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31
  have hshift:Z.shiftl 1 62=4611686018427387904:=by rfl
  have hs:CostForPrimeState values a b p i keep cutFresh cutAfterKeep after:=by assumption
  have hbounds:=state_cost_bounds (by omega : Zlength values≤1000000) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ hs
  have hc:cost=ElemCost b p v:=by assumption
  have hcost:=elem_cost_bound (p:=p) (x:=v) (show 0≤b ∧ b≤1000000000 by omega)
  rw [←hc] at hcost
  simp only [INF] at hbounds hcost
  simp only [hshift] at *
  have heq : (((min (α := Int)) (((4611686018427387904 : Int))) (((min (α := Int)) ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)) ((after + cost)))))) = ((after + cost)) := by
    have hf := hbounds.2.1
    have hca := hbounds.2.2.1
    have ha := hbounds.2.2.2
    clear * - PreH1 PreH2 PreH3 PreH4 PreH5 PreH21 PreH22 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 hf hca ha hcost
    omega
  rw [heq]
  clear hbounds hcost hs hc
  (repeat' _andp_split_right) <;>
    first | (_dump_pure_right; first | assumption | exact True.intro | omega) | cancel

theorem proof_of_cost_for_prime_entail_wit_7_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_7_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_7_2
  left
  intro values arr n a b p i v cost keep cutFresh cutAfterKeep after PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31
  have hshift:Z.shiftl 1 62=4611686018427387904:=by rfl
  have hs:CostForPrimeState values a b p i keep cutFresh cutAfterKeep after:=by assumption
  have hbounds:=state_cost_bounds (by omega : Zlength values≤1000000) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ hs
  have hc:cost=ElemCost b p v:=by assumption
  have hcost:=elem_cost_bound (p:=p) (x:=v) (show 0≤b ∧ b≤1000000000 by omega)
  rw [←hc] at hcost
  simp only [INF] at hbounds hcost
  simp only [hshift] at *
  have heq : (((min (α := Int)) (((4611686018427387904 : Int))) (((min (α := Int)) ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)) ((after + cost)))))) = ((after + cost)) := by
    have hf := hbounds.2.1
    have hca := hbounds.2.2.1
    have ha := hbounds.2.2.2
    clear * - PreH1 PreH2 PreH3 PreH4 PreH5 PreH21 PreH22 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 hf hca ha hcost
    omega
  rw [heq]
  clear hbounds hcost hs hc
  (repeat' _andp_split_right) <;>
    first | (_dump_pure_right; first | assumption | exact True.intro | omega) | cancel

theorem proof_of_cost_for_prime_entail_wit_7_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_7_3 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_7_3
  left
  intro values arr n a b p i v cost keep cutFresh cutAfterKeep after PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30
  have hshift:Z.shiftl 1 62=4611686018427387904:=by rfl
  have hs:CostForPrimeState values a b p i keep cutFresh cutAfterKeep after:=by assumption
  have hbounds:=state_cost_bounds (by omega : Zlength values≤1000000) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ hs
  have hc:cost=ElemCost b p v:=by assumption
  have hcost:=elem_cost_bound (p:=p) (x:=v) (show 0≤b ∧ b≤1000000000 by omega)
  rw [←hc] at hcost
  simp only [INF] at hbounds hcost
  simp only [hshift] at *
  have heq : (((min (α := Int)) (((4611686018427387904 : Int))) (((min (α := Int)) ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)) ((after + cost)))))) = (((4611686018427387904 : Int))) := by
    have hf := hbounds.2.1
    have hca := hbounds.2.2.1
    have ha := hbounds.2.2.2
    clear * - PreH1 PreH2 PreH3 PreH4 PreH20 PreH21 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 hf hca ha hcost
    omega
  rw [heq]
  clear hbounds hcost hs hc
  (repeat' _andp_split_right) <;>
    first | (_dump_pure_right; first | assumption | exact True.intro | omega) | cancel

theorem proof_of_cost_for_prime_entail_wit_7_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_7_4 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_7_4
  left
  intro values arr n a b p i v cost keep cutFresh cutAfterKeep after PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30
  have hshift:Z.shiftl 1 62=4611686018427387904:=by rfl
  have hs:CostForPrimeState values a b p i keep cutFresh cutAfterKeep after:=by assumption
  have hbounds:=state_cost_bounds (by omega : Zlength values≤1000000) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ hs
  have hc:cost=ElemCost b p v:=by assumption
  have hcost:=elem_cost_bound (p:=p) (x:=v) (show 0≤b ∧ b≤1000000000 by omega)
  rw [←hc] at hcost
  simp only [INF] at hbounds hcost
  simp only [hshift] at *
  have heq : (((min (α := Int)) (((4611686018427387904 : Int))) (((min (α := Int)) ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)) ((after + cost)))))) = ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)) := by
    have hf := hbounds.2.1
    have hca := hbounds.2.2.1
    have ha := hbounds.2.2.2
    clear * - PreH1 PreH2 PreH3 PreH4 PreH20 PreH21 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 hf hca ha hcost
    omega
  rw [heq]
  clear hbounds hcost hs hc
  (repeat' _andp_split_right) <;>
    first | (_dump_pure_right; first | assumption | exact True.intro | omega) | cancel

theorem proof_of_cost_for_prime_entail_wit_7_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_7_5 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_7_5
  left
  intro values arr n a b p i v cost keep cutFresh cutAfterKeep after PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31
  have hshift:Z.shiftl 1 62=4611686018427387904:=by rfl
  have hs:CostForPrimeState values a b p i keep cutFresh cutAfterKeep after:=by assumption
  have hbounds:=state_cost_bounds (by omega : Zlength values≤1000000) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ hs
  have hc:cost=ElemCost b p v:=by assumption
  have hcost:=elem_cost_bound (p:=p) (x:=v) (show 0≤b ∧ b≤1000000000 by omega)
  rw [←hc] at hcost
  simp only [INF] at hbounds hcost
  simp only [hshift] at *
  have heq : (((min (α := Int)) (((4611686018427387904 : Int))) (((min (α := Int)) ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)) ((after + cost)))))) = ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)) := by
    have hf := hbounds.2.1
    have hca := hbounds.2.2.1
    have ha := hbounds.2.2.2
    clear * - PreH1 PreH2 PreH3 PreH4 PreH5 PreH21 PreH22 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 hf hca ha hcost
    omega
  rw [heq]
  clear hbounds hcost hs hc
  (repeat' _andp_split_right) <;>
    first | (_dump_pure_right; first | assumption | exact True.intro | omega) | cancel

theorem proof_of_cost_for_prime_entail_wit_7_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_7_6 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_7_6
  left
  intro values arr n a b p i v cost keep cutFresh cutAfterKeep after PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31
  have hshift:Z.shiftl 1 62=4611686018427387904:=by rfl
  have hs:CostForPrimeState values a b p i keep cutFresh cutAfterKeep after:=by assumption
  have hbounds:=state_cost_bounds (by omega : Zlength values≤1000000) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ hs
  have hc:cost=ElemCost b p v:=by assumption
  have hcost:=elem_cost_bound (p:=p) (x:=v) (show 0≤b ∧ b≤1000000000 by omega)
  rw [←hc] at hcost
  simp only [INF] at hbounds hcost
  simp only [hshift] at *
  have heq : (((min (α := Int)) (((4611686018427387904 : Int))) (((min (α := Int)) ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)) ((after + cost)))))) = (((4611686018427387904 : Int))) := by
    have hf := hbounds.2.1
    have hca := hbounds.2.2.1
    have ha := hbounds.2.2.2
    clear * - PreH1 PreH2 PreH3 PreH4 PreH5 PreH21 PreH22 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 hf hca ha hcost
    omega
  rw [heq]
  clear hbounds hcost hs hc
  (repeat' _andp_split_right) <;>
    first | (_dump_pure_right; first | assumption | exact True.intro | omega) | cancel

theorem proof_of_cost_for_prime_entail_wit_7_7 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_7_7 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_7_7
  left
  intro values arr n a b p i v cost keep cutFresh cutAfterKeep after PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28
  have hshift:Z.shiftl 1 62=4611686018427387904:=by rfl
  have hs:CostForPrimeState values a b p i keep cutFresh cutAfterKeep after:=by assumption
  have hbounds:=state_cost_bounds (by omega : Zlength values≤1000000) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ hs
  have hc:cost=ElemCost b p v:=by assumption
  have hcost:=elem_cost_bound (p:=p) (x:=v) (show 0≤b ∧ b≤1000000000 by omega)
  rw [←hc] at hcost
  simp only [INF] at hbounds hcost
  simp only [hshift] at *
  have heq : (((min (α := Int)) (((4611686018427387904 : Int))) (((min (α := Int)) ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)) ((after + cost)))))) = (((4611686018427387904 : Int))) := by
    have hf := hbounds.2.1
    have hca := hbounds.2.2.1
    have ha := hbounds.2.2.2
    clear * - PreH1 PreH2 PreH18 PreH19 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 hf hca ha hcost
    omega
  rw [heq]
  clear hbounds hcost hs hc
  (repeat' _andp_split_right) <;>
    first | (_dump_pure_right; first | assumption | exact True.intro | omega) | cancel

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_proof_manual
