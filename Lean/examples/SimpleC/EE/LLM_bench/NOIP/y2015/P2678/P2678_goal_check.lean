import SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_proof_auto
import SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_proof_manual

namespace SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_goal_check

open SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_proof_auto
open SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_proof_manual

open SimpleC.SL.CNotation SimpleC.SL.SeparationLogic SimpleC.SL.CommonAssertion

def VC_Correctness [programVariables : CEnv] : SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_goal.VC_Correct (programVariables := programVariables) where
  proof_of_feasible_safety_wit_1 := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_proof_auto.proof_of_feasible_safety_wit_1
  proof_of_feasible_safety_wit_2 := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_proof_auto.proof_of_feasible_safety_wit_2
  proof_of_feasible_safety_wit_3 := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_proof_auto.proof_of_feasible_safety_wit_3
  proof_of_feasible_safety_wit_4 := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_proof_auto.proof_of_feasible_safety_wit_4
  proof_of_feasible_safety_wit_5 := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_proof_auto.proof_of_feasible_safety_wit_5
  proof_of_feasible_safety_wit_7 := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_proof_auto.proof_of_feasible_safety_wit_7
  proof_of_feasible_safety_wit_8 := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_proof_auto.proof_of_feasible_safety_wit_8
  proof_of_feasible_safety_wit_9 := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_proof_auto.proof_of_feasible_safety_wit_9
  proof_of_feasible_safety_wit_10 := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_proof_auto.proof_of_feasible_safety_wit_10
  proof_of_feasible_safety_wit_11 := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_proof_auto.proof_of_feasible_safety_wit_11
  proof_of_feasible_safety_wit_12 := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_proof_auto.proof_of_feasible_safety_wit_12
  proof_of_feasible_partial_solve_wit_1 := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_proof_auto.proof_of_feasible_partial_solve_wit_1
  proof_of_feasible_partial_solve_wit_2 := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_proof_auto.proof_of_feasible_partial_solve_wit_2
  proof_of_P2678_safety_wit_1 := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_proof_auto.proof_of_P2678_safety_wit_1
  proof_of_P2678_safety_wit_3 := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_proof_auto.proof_of_P2678_safety_wit_3
  proof_of_P2678_safety_wit_4 := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_proof_auto.proof_of_P2678_safety_wit_4
  proof_of_P2678_safety_wit_5 := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_proof_auto.proof_of_P2678_safety_wit_5
  proof_of_P2678_safety_wit_6 := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_proof_auto.proof_of_P2678_safety_wit_6
  proof_of_P2678_safety_wit_7 := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_proof_auto.proof_of_P2678_safety_wit_7
  proof_of_P2678_safety_wit_8 := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_proof_auto.proof_of_P2678_safety_wit_8
  proof_of_P2678_safety_wit_9 := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_proof_auto.proof_of_P2678_safety_wit_9
  proof_of_P2678_safety_wit_11 := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_proof_auto.proof_of_P2678_safety_wit_11
  proof_of_P2678_entail_wit_2_1 := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_proof_auto.proof_of_P2678_entail_wit_2_1
  proof_of_P2678_entail_wit_2_2 := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_proof_auto.proof_of_P2678_entail_wit_2_2
  proof_of_P2678_entail_wit_3_1 := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_proof_auto.proof_of_P2678_entail_wit_3_1
  proof_of_P2678_entail_wit_3_2 := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_proof_auto.proof_of_P2678_entail_wit_3_2
  proof_of_P2678_partial_solve_wit_1 := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_proof_auto.proof_of_P2678_partial_solve_wit_1
  proof_of_feasible_safety_wit_6 := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_proof_manual.proof_of_feasible_safety_wit_6
  proof_of_feasible_entail_wit_1 := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_proof_manual.proof_of_feasible_entail_wit_1
  proof_of_feasible_entail_wit_2_1 := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_proof_manual.proof_of_feasible_entail_wit_2_1
  proof_of_feasible_entail_wit_2_2 := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_proof_manual.proof_of_feasible_entail_wit_2_2
  proof_of_feasible_return_wit_1 := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_proof_manual.proof_of_feasible_return_wit_1
  proof_of_feasible_return_wit_2 := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_proof_manual.proof_of_feasible_return_wit_2
  proof_of_P2678_safety_wit_2 := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_proof_manual.proof_of_P2678_safety_wit_2
  proof_of_P2678_safety_wit_10 := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_proof_manual.proof_of_P2678_safety_wit_10
  proof_of_P2678_entail_wit_1 := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_proof_manual.proof_of_P2678_entail_wit_1
  proof_of_P2678_entail_wit_4_1 := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_proof_manual.proof_of_P2678_entail_wit_4_1
  proof_of_P2678_entail_wit_4_2 := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_proof_manual.proof_of_P2678_entail_wit_4_2
  proof_of_P2678_return_wit_1 := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_proof_manual.proof_of_P2678_return_wit_1
  proof_of_P2678_partial_solve_wit_1_pure := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_proof_manual.proof_of_P2678_partial_solve_wit_1_pure

end SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_goal_check
