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
local instance cost_cut_SacContext : SacContext := ⟨naive_C_Rules⟩
local instance cost_cut_SacArchContext : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance cost_cut_SacEndianContext : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩

theorem proof_of_cost_for_prime_entail_wit_5_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_5_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_5_1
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
  have heq : (((min (α := Int)) (((4611686018427387904 : Int))) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) ((((4611686018427387904 : Int)) - (i * ((4611686018427387904 : Int))))))))))) = ((cutAfterKeep + a)) := by
    have hk := hbounds.1
    have hca := hbounds.2.2.1
    clear * - PreH1 PreH2 PreH3 PreH4 PreH6 PreH7 PreH15 PreH23 PreH24 PreH27 PreH28 hk hca
    omega
  rw [heq]
  clear hbounds hcost hs hc
  (repeat' _andp_split_right) <;>
    first | (_dump_pure_right; first | assumption | exact True.intro | omega) | cancel

theorem proof_of_cost_for_prime_entail_wit_5_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_5_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_5_2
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
  have heq : (((min (α := Int)) (((4611686018427387904 : Int))) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) ((((4611686018427387904 : Int)) - (i * ((4611686018427387904 : Int))))))))))) = ((cutAfterKeep + a)) := by
    have hk := hbounds.1
    have hca := hbounds.2.2.1
    clear * - PreH1 PreH2 PreH3 PreH5 PreH6 PreH14 PreH22 PreH23 PreH26 PreH27 hk hca
    omega
  rw [heq]
  clear hbounds hcost hs hc
  (repeat' _andp_split_right) <;>
    first | (_dump_pure_right; first | assumption | exact True.intro | omega) | cancel

theorem proof_of_cost_for_prime_entail_wit_3_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_3_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_3_1
  left
  intro values arr n a b p i v cost keep cutFresh cutAfterKeep after PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27
  have hshift:Z.shiftl 1 62=4611686018427387904:=by rfl
  have hs:CostForPrimeState values a b p i keep cutFresh cutAfterKeep after:=by assumption
  have hbounds:=state_cost_bounds (by omega : Zlength values≤1000000) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ hs
  have hc:cost=ElemCost b p v:=by assumption
  have hcost:=elem_cost_bound (p:=p) (x:=v) (show 0≤b ∧ b≤1000000000 by omega)
  rw [←hc] at hcost
  simp only [INF] at hbounds hcost
  simp only [hshift] at *
  have heq : (((min (α := Int)) (((4611686018427387904 : Int))) ((keep + cost)))) = (((4611686018427387904 : Int))) := by
    have hk := hbounds.1
    clear * - PreH1 PreH17 PreH18 PreH19 PreH20 hk hcost
    omega
  rw [heq]
  clear hbounds hcost hs hc
  (repeat' _andp_split_right) <;>
    first | (_dump_pure_right; first | assumption | exact True.intro | omega) | cancel

theorem proof_of_cost_for_prime_entail_wit_3_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_3_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_3_2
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
  have heq : (((min (α := Int)) (((4611686018427387904 : Int))) ((keep + cost)))) = (((4611686018427387904 : Int))) := by
    have hk := hbounds.1
    clear * - PreH1 PreH2 PreH18 PreH19 PreH20 PreH21 hk hcost
    omega
  rw [heq]
  clear hbounds hcost hs hc
  (repeat' _andp_split_right) <;>
    first | (_dump_pure_right; first | assumption | exact True.intro | omega) | cancel

theorem proof_of_cost_for_prime_entail_wit_3_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_3_3 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_3_3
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
  have heq : (((min (α := Int)) (((4611686018427387904 : Int))) ((keep + cost)))) = ((keep + cost)) := by
    have hk := hbounds.1
    clear * - PreH1 PreH2 PreH18 PreH19 PreH20 PreH21 hk hcost
    omega
  rw [heq]
  clear hbounds hcost hs hc
  (repeat' _andp_split_right) <;>
    first | (_dump_pure_right; first | assumption | exact True.intro | omega) | cancel

theorem proof_of_cost_for_prime_entail_wit_4_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_4_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_4_1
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
  have heq : (((min (α := Int)) (((4611686018427387904 : Int))) ((cutFresh + a)))) = (((4611686018427387904 : Int))) := by
    have hf := hbounds.2.1
    clear * - PreH1 PreH3 PreH4 PreH22 PreH23 hf
    omega
  rw [heq]
  clear hbounds hcost hs hc
  (repeat' _andp_split_right) <;>
    first | (_dump_pure_right; first | assumption | exact True.intro | omega) | cancel

theorem proof_of_cost_for_prime_entail_wit_4_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_4_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_4_2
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
  have heq : (((min (α := Int)) (((4611686018427387904 : Int))) ((cutFresh + a)))) = ((cutFresh + a)) := by
    have hf := hbounds.2.1
    clear * - PreH1 PreH3 PreH4 PreH22 PreH23 hf
    omega
  rw [heq]
  clear hbounds hcost hs hc
  (repeat' _andp_split_right) <;>
    first | (_dump_pure_right; first | assumption | exact True.intro | omega) | cancel

theorem proof_of_cost_for_prime_entail_wit_5_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_5_3 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_5_3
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
  have heq : (((min (α := Int)) (((4611686018427387904 : Int))) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) ((((4611686018427387904 : Int)) - (i * ((4611686018427387904 : Int))))))))))) = ((cutAfterKeep + a)) := by
    have hk := hbounds.1
    have hca := hbounds.2.2.1
    clear * - PreH1 PreH2 PreH3 PreH4 PreH6 PreH7 PreH15 PreH23 PreH24 PreH27 PreH28 hk hca
    omega
  rw [heq]
  clear hbounds hcost hs hc
  (repeat' _andp_split_right) <;>
    first | (_dump_pure_right; first | assumption | exact True.intro | omega) | cancel

theorem proof_of_cost_for_prime_entail_wit_5_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_5_4 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_5_4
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
  have heq : (((min (α := Int)) (((4611686018427387904 : Int))) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) ((((4611686018427387904 : Int)) - (i * ((4611686018427387904 : Int))))))))))) = (((4611686018427387904 : Int))) := by
    have hk := hbounds.1
    have hca := hbounds.2.2.1
    clear * - PreH1 PreH2 PreH3 PreH5 PreH6 PreH14 PreH22 PreH23 PreH26 PreH27 hk hca
    omega
  rw [heq]
  clear hbounds hcost hs hc
  (repeat' _andp_split_right) <;>
    first | (_dump_pure_right; first | assumption | exact True.intro | omega) | cancel

theorem proof_of_cost_for_prime_entail_wit_5_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_5_5 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_5_5
  left
  intro values arr n a b p i v cost keep cutFresh cutAfterKeep after PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29
  have hshift:Z.shiftl 1 62=4611686018427387904:=by rfl
  have hs:CostForPrimeState values a b p i keep cutFresh cutAfterKeep after:=by assumption
  have hbounds:=state_cost_bounds (by omega : Zlength values≤1000000) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ hs
  have hc:cost=ElemCost b p v:=by assumption
  have hcost:=elem_cost_bound (p:=p) (x:=v) (show 0≤b ∧ b≤1000000000 by omega)
  rw [←hc] at hcost
  simp only [INF] at hbounds hcost
  simp only [hshift] at *
  have heq : (((min (α := Int)) (((4611686018427387904 : Int))) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) ((((4611686018427387904 : Int)) - (i * ((4611686018427387904 : Int))))))))))) = (((4611686018427387904 : Int))) := by
    have hk := hbounds.1
    have hca := hbounds.2.2.1
    clear * - PreH1 PreH2 PreH4 PreH5 PreH13 PreH21 PreH22 PreH25 PreH26 hk hca
    omega
  rw [heq]
  clear hbounds hcost hs hc
  (repeat' _andp_split_right) <;>
    first | (_dump_pure_right; first | assumption | exact True.intro | omega) | cancel

theorem proof_of_cost_for_prime_entail_wit_5_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_5_6 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_5_6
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
  have heq : (((min (α := Int)) (((4611686018427387904 : Int))) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) ((((4611686018427387904 : Int)) - (i * ((4611686018427387904 : Int))))))))))) = ((keep + a)) := by
    have hk := hbounds.1
    have hca := hbounds.2.2.1
    clear * - PreH1 PreH2 PreH3 PreH5 PreH6 PreH14 PreH22 PreH23 PreH26 PreH27 hk hca
    omega
  rw [heq]
  clear hbounds hcost hs hc
  (repeat' _andp_split_right) <;>
    first | (_dump_pure_right; first | assumption | exact True.intro | omega) | cancel

theorem proof_of_cost_for_prime_entail_wit_5_7 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_5_7 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_5_7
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
  have heq : (((min (α := Int)) (((4611686018427387904 : Int))) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) ((((4611686018427387904 : Int)) - (i * ((4611686018427387904 : Int))))))))))) = ((keep + a)) := by
    have hk := hbounds.1
    have hca := hbounds.2.2.1
    clear * - PreH1 PreH2 PreH3 PreH4 PreH6 PreH7 PreH15 PreH23 PreH24 PreH27 PreH28 hk hca
    omega
  rw [heq]
  clear hbounds hcost hs hc
  (repeat' _andp_split_right) <;>
    first | (_dump_pure_right; first | assumption | exact True.intro | omega) | cancel

theorem proof_of_cost_for_prime_entail_wit_5_8 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_5_8 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_5_8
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
  have heq : (((min (α := Int)) (((4611686018427387904 : Int))) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) ((((4611686018427387904 : Int)) - (i * ((4611686018427387904 : Int))))))))))) = (((4611686018427387904 : Int))) := by
    have hk := hbounds.1
    have hca := hbounds.2.2.1
    clear * - PreH1 PreH2 PreH3 PreH5 PreH6 PreH14 PreH22 PreH23 PreH26 PreH27 hk hca
    omega
  rw [heq]
  clear hbounds hcost hs hc
  (repeat' _andp_split_right) <;>
    first | (_dump_pure_right; first | assumption | exact True.intro | omega) | cancel

theorem proof_of_cost_for_prime_entail_wit_5_9 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_5_9 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_5_9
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
  have heq : (((min (α := Int)) (((4611686018427387904 : Int))) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) ((((4611686018427387904 : Int)) - (i * ((4611686018427387904 : Int))))))))))) = (((4611686018427387904 : Int))) := by
    have hk := hbounds.1
    have hca := hbounds.2.2.1
    clear * - PreH1 PreH2 PreH3 PreH4 PreH6 PreH7 PreH15 PreH23 PreH24 PreH27 PreH28 hk hca
    omega
  rw [heq]
  clear hbounds hcost hs hc
  (repeat' _andp_split_right) <;>
    first | (_dump_pure_right; first | assumption | exact True.intro | omega) | cancel

theorem proof_of_cost_for_prime_entail_wit_6_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_6_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_6_1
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
  have heq : (((min (α := Int)) (cutFresh) (cutAfterKeep))) = (cutFresh) := by
    have hf := hbounds.2.1
    have hca := hbounds.2.2.1
    clear * - PreH1 PreH22 PreH23 PreH24 PreH25 hf hca
    omega
  rw [heq]
  clear hbounds hcost hs hc
  (repeat' _andp_split_right) <;>
    first | (_dump_pure_right; first | assumption | exact True.intro | omega) | cancel

theorem proof_of_cost_for_prime_entail_wit_6_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_6_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_6_2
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
  have heq : (((min (α := Int)) (cutFresh) (cutAfterKeep))) = (cutAfterKeep) := by
    have hf := hbounds.2.1
    have hca := hbounds.2.2.1
    clear * - PreH1 PreH22 PreH23 PreH24 PreH25 hf hca
    omega
  rw [heq]
  clear hbounds hcost hs hc
  (repeat' _andp_split_right) <;>
    first | (_dump_pure_right; first | assumption | exact True.intro | omega) | cancel

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_proof_manual
