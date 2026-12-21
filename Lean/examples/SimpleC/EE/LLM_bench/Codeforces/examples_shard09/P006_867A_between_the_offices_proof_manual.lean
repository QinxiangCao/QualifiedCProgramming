import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P006_867A_between_the_offices_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P006_867A_between_the_offices_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P006_867A_between_the_offices_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩

theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P006_867A_between_the_offices_goal.solver_entail_wit_1 := by
  left
  pre_process
  have h0 : Znth 0 (days++[0]) 0 = Znth 0 days 0 := ListLib.app_Znth1 0 days [0] 0 (by change 0 ≤ (0:Int) ∧ 0 < Zlength days; omega)
  have hn : Znth (n-1) (days++[0]) 0 = Znth (n-1) days 0 := ListLib.app_Znth1 0 days [0] (n-1) (by change 0 ≤ n-1 ∧ n-1 < Zlength days; omega)
  entailer!

theorem proof_of_solver_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P006_867A_between_the_offices_goal.solver_return_wit_1 := by
  left
  pre_process
  have ha : ∀ i, 0 ≤ i ∧ i < Zlength days → Znth i days 0=83 ∨ Znth i days 0=70 := by
    intro i hi
    apply PreH7
    omega
  have hb := transition_count_balance_by_endpoints__endpoint_verdicts days (by omega) ha
  have hf : Znth 0 days 0 = 70 := by
    rcases ha 0 (by omega) with h | h
    · exact False.elim (PreH1 (PreH2.symm.trans h))
    · exact h
  have hs : Spec days false := by
    right
    refine ⟨rfl,?_⟩
    rw [hf] at hb
    simp only [show (70:Int) ≠ 83 by decide,if_false] at hb
    split_ifs at hb <;> omega
  have hv : VerdictCode false 0 := Or.inr ⟨rfl,rfl⟩
  Exists false
  entailer!

theorem proof_of_solver_return_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P006_867A_between_the_offices_goal.solver_return_wit_2 := by
  left
  pre_process
  have ha : ∀ i, 0 ≤ i ∧ i < Zlength days → Znth i days 0=83 ∨ Znth i days 0=70 := by
    intro i hi
    apply PreH8
    omega
  have hb := transition_count_balance_by_endpoints__endpoint_verdicts days (by omega) ha
  have hf : Znth 0 days 0 = 83 := PreH3.trans PreH2
  have hl : Znth (Zlength days-1) days 0 = 70 := by rw [← PreH5]; exact PreH4.trans PreH1
  have hs : Spec days true := by
    left
    refine ⟨rfl,?_⟩
    rw [hf,hl] at hb
    change TransitionCount days 83 70 - TransitionCount days 70 83 = 1 at hb
    change TransitionCount days 70 83 < TransitionCount days 83 70
    omega
  have hv : VerdictCode true 1 := Or.inl ⟨rfl,rfl⟩
  Exists true
  entailer!

theorem proof_of_solver_return_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P006_867A_between_the_offices_goal.solver_return_wit_3 := by
  left
  pre_process
  have ha : ∀ i, 0 ≤ i ∧ i < Zlength days → Znth i days 0=83 ∨ Znth i days 0=70 := by
    intro i hi
    apply PreH8
    omega
  have hb := transition_count_balance_by_endpoints__endpoint_verdicts days (by omega) ha
  have hf : Znth 0 days 0 = 83 := PreH3.trans PreH2
  have hl : Znth (Zlength days-1) days 0 = 83 := by
    rcases ha (Zlength days-1) (by omega) with h | h
    · exact h
    · rw [← PreH5] at h
      exact False.elim (PreH1 (PreH4.symm.trans h))
  have hs : Spec days false := by
    right
    refine ⟨rfl,?_⟩
    rw [hf,hl] at hb
    simp only [if_pos rfl,if_neg (by decide : (70:Int) ≠ 83),Int.sub_zero,Int.sub_self] at hb
    omega
  have hv : VerdictCode false 0 := Or.inr ⟨rfl,rfl⟩
  Exists false
  entailer!

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P006_867A_between_the_offices_proof_manual
