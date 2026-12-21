import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P019_1807G2_subsequence_addition_hard_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P019_1807G2_subsequence_addition_hard_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P019_1807G2_subsequence_addition_hard_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩

theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P019_1807G2_subsequence_addition_hard_goal.solver_entail_wit_1 := by
  left
  pre_process
  have hb : ∀ k, 0 ≤ k ∧ k < n → 1 ≤ Znth k sorted 0 ∧ Znth k sorted 0 ≤ 200000 := by
    intro k hk
    exact sorted_index_bounds_from_permutation__prefix_state input sorted 1 200000 PreH9 PreH2 k (by omega)
  have hs : PrefixAdditionState sorted 1 1 := by
    refine ⟨⟨by omega,by omega⟩,?_,PreH1,?_⟩
    · have he := sublist_single 0 0 sorted (by omega)
      change sublist 0 1 sorted = [Znth 0 sorted 0] at he
      rw [he,PreH1]
      rfl
    · intro k hk; omega
  Exists sorted
  entailer!

theorem proof_of_solver_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P019_1807G2_subsequence_addition_hard_goal.solver_entail_wit_2 := by
  left
  pre_process
  have hb := PreH10 i ⟨by omega,PreH2⟩
  have hs : PrefixAdditionState sorted (i+1) (sum+Znth i sorted 0) := by
    rcases PreH15 with ⟨⟨hlo,hhi⟩,ht,hh,hp⟩
    refine ⟨⟨by omega,by omega⟩,?_,hh,?_⟩
    · rw [sum_sublist_succ__prefix_state sorted i (by omega),← ht]
    · intro k hk
      by_cases hki : k<i
      · exact hp k ⟨hk.1,hki⟩
      · have he : k=i := by omega
        subst k
        rw [← ht]
        exact PreH1
  Exists sorted
  entailer!

theorem proof_of_solver_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P019_1807G2_subsequence_addition_hard_goal.solver_return_wit_1 := by
  left
  pre_process
  have ha := prefix_state_at_end_sorted_acceptance__decision_results sorted i sum (by omega) PreH14
  have hs : Spec input 1 := (PreH8 1).mpr ⟨Or.inr rfl,⟨fun _ => ha,fun _ => rfl⟩⟩
  Exists sorted
  entailer!

theorem proof_of_solver_return_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P019_1807G2_subsequence_addition_hard_goal.solver_return_wit_2 := by
  left
  pre_process
  have hn := prefix_state_violation_not_sorted_acceptance__decision_results sorted i sum (by omega) PreH15 PreH1
  have hs : Spec input 0 := (PreH9 0).mpr ⟨Or.inl rfl,⟨fun h => by omega,fun ha => False.elim (hn ha)⟩⟩
  Exists sorted
  entailer!

theorem proof_of_solver_return_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P019_1807G2_subsequence_addition_hard_goal.solver_return_wit_3 := by
  left
  pre_process
  have hn : ¬SortedAcceptance sorted := fun h => PreH1 h.2.1
  have hs : Spec input 0 := (PreH5 0).mpr ⟨Or.inl rfl,⟨fun h => by omega,fun ha => False.elim (hn ha)⟩⟩
  Exists sorted
  entailer!

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P019_1807G2_subsequence_addition_hard_proof_manual
