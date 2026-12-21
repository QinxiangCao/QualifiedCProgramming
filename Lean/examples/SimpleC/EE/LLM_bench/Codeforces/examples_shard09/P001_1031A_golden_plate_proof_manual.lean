import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P001_1031A_golden_plate_goal
set_option maxHeartbeats 200000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P001_1031A_golden_plate_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P001_1031A_golden_plate_lib

theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P001_1031A_golden_plate_goal.solver_entail_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P001_1031A_golden_plate_goal.solver_entail_wit_1
  right
  intro w h k PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 state hh
  change 4*k≤min w h+1 at PreH6
  have hm := Int.min_le_left w h
  have hk : k≤25 := by omega
  exact ⟨hk,hh.2⟩

theorem proof_of_solver_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P001_1031A_golden_plate_goal.solver_entail_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P001_1031A_golden_plate_goal.solver_entail_wit_2
  right
  intro w h k i total PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 state hh
  change 4*k≤min w h+1 at PreH8
  have hmw := Int.min_le_left w h
  have hmh := Int.min_le_right w h
  have hprod := Int.mul_nonneg (show 0≤i by omega) (show 0≤i+1 by omega)
  have hbound := Int.mul_nonneg (show 0≤25-(i+1) by omega) (show 0≤w+h-2 by omega)
  have heq : (2*i*(w+h-2)-8*i*(i-1))+(2*((w-4*i)+(h-4*i))-4)=2*(i+1)*(w+h-2)-8*(i+1)*(i+1-1) := by ring
  have hup : (2*i*(w+h-2)-8*i*(i-1))+(2*((w-4*i)+(h-4*i))-4)≤10000 := by nlinarith
  have hlo : 0≤(2*i*(w+h-2)-8*i*(i-1))+(2*((w-4*i)+(h-4*i))-4) := by nlinarith
  exact ⟨hup,hlo,heq,hh.2⟩

theorem proof_of_solver_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P001_1031A_golden_plate_goal.solver_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P001_1031A_golden_plate_goal.solver_return_wit_1
  right
  intro w h k i total PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 state hh
  change 4*k≤min w h+1 at PreH8
  have hmw := Int.min_le_left w h
  have hmh := Int.min_le_right w h
  have hi : i=k := by omega
  subst i
  exact ⟨ring_cardinality w h k (by omega) (by omega) (by omega) (by omega),hh.2⟩
end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P001_1031A_golden_plate_proof_manual
