import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P016_450A_jzzhu_and_children_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P016_450A_jzzhu_and_children_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P016_450A_jzzhu_and_children_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩


theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P016_450A_jzzhu_and_children_goal.solver_entail_wit_1 := by
  right
  intro wants_data n m H1 H2 H3 H4 H5 H6 state hh
  have hp : LastMaxPrefix m wants_data 0 0 1 := ⟨by omega,Or.inl ⟨rfl,rfl,rfl⟩⟩
  exact ⟨hp,hh.2⟩

theorem proof_of_solver_entail_wit_2_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P016_450A_jzzhu_and_children_goal.solver_entail_wit_2_1 := by
  right
  intro wants_data n m i answer best H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 state hh
  have hn := H7 i (by omega)
  have hc : Z.quot (Znth i wants_data 0+m-1) m=CandyTurns m (Znth i wants_data 0) := by
    unfold Z.quot CandyTurns Z.div
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega),Int.fdiv_eq_ediv_of_nonneg _ (by omega)]
  exact ⟨last_max_update_ge m wants_data i best answer _ (by omega) H11 hc H1,hh.2⟩

theorem proof_of_solver_entail_wit_2_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P016_450A_jzzhu_and_children_goal.solver_entail_wit_2_2 := by
  right
  intro wants_data n m i answer best H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 state hh
  have hn := H7 i (by omega)
  have hc : Z.quot (Znth i wants_data 0+m-1) m=CandyTurns m (Znth i wants_data 0) := by
    unfold Z.quot CandyTurns Z.div
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega),Int.fdiv_eq_ediv_of_nonneg _ (by omega)]
  have hp := candy_turns_pos m (Znth i wants_data 0) (by omega) (by omega)
  exact ⟨last_max_update_lt m wants_data i best answer _ (by omega) (by omega) H11 hc H1,hh.2⟩

theorem proof_of_solver_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P016_450A_jzzhu_and_children_goal.solver_return_wit_1 := by
  right
  intro wants_data n m i answer best H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 state hh
  have hi : i=Zlength wants_data := by omega
  rw [hi] at H10
  have hp : ∀ j, 0≤j ∧ j<Zlength wants_data → 0<Znth j wants_data 0 := by
    intro j hj
    have := H6 j hj
    omega
  exact ⟨candy_last_argmax_spec m wants_data best answer (by omega) (by omega) hp H10,hh.2⟩

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P016_450A_jzzhu_and_children_proof_manual
