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
local instance cost_init_SacContext : SacContext := ⟨naive_C_Rules⟩
local instance cost_init_SacArchContext : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance cost_init_SacEndianContext : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩
local macro "flat_entailer" : tactic => `(tactic|
  ((repeat' _andp_split_right); all_goals first | (_dump_pure_right; skip) | entailer!))

theorem proof_of_cost_for_prime_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_1
  left
  intro values arr n a b p PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9
  change (naive_C_Rules.IntArray.full arr n values)
|--
  “ ((0 : Int) <= a) ” &&
  “ (a <= 1000000000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (2 <= p) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 4611686018427387904) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 4611686018427387904) ” &&
  “ ((0 : Int) <= (Z.shiftl 1 62)) ” &&
  “ ((Z.shiftl 1 62) <= 4611686018427387904) ” &&
  “ ((0 : Int) <= (Z.shiftl 1 62)) ” &&
  “ ((Z.shiftl 1 62) <= 4611686018427387904) ” &&
  “ (CostForPrimeState values a b p (0 : Int) (0 : Int) (0 : Int) (Z.shiftl 1 62) (Z.shiftl 1 62)) ”
  &&  (naive_C_Rules.IntArray.full arr n values)
  have hs:=initial_state values a b p
  change CostForPrimeState values a b p 0 0 0 (Z.shiftl 1 62) (Z.shiftl 1 62) at hs
  have hshift:Z.shiftl 1 62=4611686018427387904:=by rfl
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_cost_for_prime_entail_wit_2_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_2_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_2_1
  left
  intro values arr n a b p i keep cutFresh cutAfterKeep after PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22
  change (naive_C_Rules.IntArray.full arr n values)
|--
  “ ((0 : Int) <= a) ” &&
  “ (a <= 1000000000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (2 <= p) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((Znth i values (0 : Int)) = (Znth i values (0 : Int))) ” &&
  “ (2 <= (Znth i values (0 : Int))) ” &&
  “ ((Znth i values (0 : Int)) <= 1000000000) ” &&
  “ ((0 : Int) = (ElemCost (b) (p) ((Znth i values (0 : Int))))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 4611686018427387904) ” &&
  “ ((0 : Int) <= keep) ” &&
  “ (keep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutFresh) ” &&
  “ (cutFresh <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutAfterKeep) ” &&
  “ (cutAfterKeep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= after) ” &&
  “ (after <= 4611686018427387904) ” &&
  “ (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after) ”
  &&  (naive_C_Rules.IntArray.full arr n values)
  have hx:=PreH10 i ⟨by omega,by omega⟩
  have he:=(elem_cost_cases b p (Znth i values 0) hx.1).1 PreH1
  have hshift:Z.shiftl 1 62=4611686018427387904:=by rfl
  simp only [INF] at he
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_cost_for_prime_entail_wit_2_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_2_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_2_2
  left
  intro values arr n a b p i keep cutFresh cutAfterKeep after PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23
  change (naive_C_Rules.IntArray.full arr n values)
|--
  “ ((0 : Int) <= a) ” &&
  “ (a <= 1000000000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (2 <= p) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((Znth i values (0 : Int)) = (Znth i values (0 : Int))) ” &&
  “ (2 <= (Znth i values (0 : Int))) ” &&
  “ ((Znth i values (0 : Int)) <= 1000000000) ” &&
  “ (b = (ElemCost (b) (p) ((Znth i values (0 : Int))))) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 4611686018427387904) ” &&
  “ ((0 : Int) <= keep) ” &&
  “ (keep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutFresh) ” &&
  “ (cutFresh <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutAfterKeep) ” &&
  “ (cutAfterKeep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= after) ” &&
  “ (after <= 4611686018427387904) ” &&
  “ (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after) ”
  &&  (naive_C_Rules.IntArray.full arr n values)
  have hx:=PreH11 i ⟨by omega,by omega⟩
  have he:=(elem_cost_cases b p (Znth i values 0) hx.1).2.1 PreH2 PreH1
  have hshift:Z.shiftl 1 62=4611686018427387904:=by rfl
  simp only [INF] at he
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_cost_for_prime_entail_wit_2_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_2_3 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_2_3
  left
  intro values arr n a b p i keep cutFresh cutAfterKeep after PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24
  change (naive_C_Rules.IntArray.full arr n values)
|--
  “ ((0 : Int) <= a) ” &&
  “ (a <= 1000000000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (2 <= p) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((Znth i values (0 : Int)) = (Znth i values (0 : Int))) ” &&
  “ (2 <= (Znth i values (0 : Int))) ” &&
  “ ((Znth i values (0 : Int)) <= 1000000000) ” &&
  “ (b = (ElemCost (b) (p) ((Znth i values (0 : Int))))) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 4611686018427387904) ” &&
  “ ((0 : Int) <= keep) ” &&
  “ (keep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutFresh) ” &&
  “ (cutFresh <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutAfterKeep) ” &&
  “ (cutAfterKeep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= after) ” &&
  “ (after <= 4611686018427387904) ” &&
  “ (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after) ”
  &&  (naive_C_Rules.IntArray.full arr n values)
  have hx:=PreH12 i ⟨by omega,by omega⟩
  have he:=(elem_cost_cases b p (Znth i values 0) hx.1).2.2.1 PreH3 PreH2 PreH1
  have hshift:Z.shiftl 1 62=4611686018427387904:=by rfl
  simp only [INF] at he
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_cost_for_prime_entail_wit_2_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_2_4 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_2_4
  left
  intro values arr n a b p i keep cutFresh cutAfterKeep after PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24
  change (naive_C_Rules.IntArray.full arr n values)
|--
  “ ((0 : Int) <= a) ” &&
  “ (a <= 1000000000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (2 <= p) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((Znth i values (0 : Int)) = (Znth i values (0 : Int))) ” &&
  “ (2 <= (Znth i values (0 : Int))) ” &&
  “ ((Znth i values (0 : Int)) <= 1000000000) ” &&
  “ ((Z.shiftl 1 62) = (ElemCost (b) (p) ((Znth i values (0 : Int))))) ” &&
  “ ((0 : Int) <= (Z.shiftl 1 62)) ” &&
  “ ((Z.shiftl 1 62) <= 4611686018427387904) ” &&
  “ ((0 : Int) <= keep) ” &&
  “ (keep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutFresh) ” &&
  “ (cutFresh <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutAfterKeep) ” &&
  “ (cutAfterKeep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= after) ” &&
  “ (after <= 4611686018427387904) ” &&
  “ (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after) ”
  &&  (naive_C_Rules.IntArray.full arr n values)
  have hx:=PreH12 i ⟨by omega,by omega⟩
  have he:=(elem_cost_cases b p (Znth i values 0) hx.1).2.2.2 PreH3 PreH2 PreH1
  have hshift:Z.shiftl 1 62=4611686018427387904:=by rfl
  simp only [INF] at he
  flat_entailer <;> first | assumption | exact True.intro | omega

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_proof_manual
