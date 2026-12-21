import SimpleC.EE.LLM_bench.Engineering.string.memchr_proof_auto
import SimpleC.EE.LLM_bench.Engineering.string.memchr_proof_manual

namespace SimpleC.EE.LLM_bench.Engineering.string.memchr_goal_check

open SimpleC.EE.LLM_bench.Engineering.string.memchr_proof_auto
open SimpleC.EE.LLM_bench.Engineering.string.memchr_proof_manual

open SimpleC.SL.CNotation SimpleC.SL.SeparationLogic SimpleC.SL.CommonAssertion

def VC_Correctness [programVariables : CEnv] : SimpleC.EE.LLM_bench.Engineering.string.memchr_goal.VC_Correct (programVariables := programVariables) where
  proof_of_memchr_safety_wit_1 := SimpleC.EE.LLM_bench.Engineering.string.memchr_proof_auto.proof_of_memchr_safety_wit_1
  proof_of_memchr_safety_wit_2 := SimpleC.EE.LLM_bench.Engineering.string.memchr_proof_auto.proof_of_memchr_safety_wit_2
  proof_of_memchr_safety_wit_3 := SimpleC.EE.LLM_bench.Engineering.string.memchr_proof_auto.proof_of_memchr_safety_wit_3
  proof_of_memchr_safety_wit_4 := SimpleC.EE.LLM_bench.Engineering.string.memchr_proof_auto.proof_of_memchr_safety_wit_4
  proof_of_memchr_entail_wit_2 := SimpleC.EE.LLM_bench.Engineering.string.memchr_proof_auto.proof_of_memchr_entail_wit_2
  proof_of_memchr_partial_solve_wit_1 := SimpleC.EE.LLM_bench.Engineering.string.memchr_proof_auto.proof_of_memchr_partial_solve_wit_1
  proof_of_memchr_entail_wit_1 := SimpleC.EE.LLM_bench.Engineering.string.memchr_proof_manual.proof_of_memchr_entail_wit_1
  proof_of_memchr_return_wit_1 := SimpleC.EE.LLM_bench.Engineering.string.memchr_proof_manual.proof_of_memchr_return_wit_1
  proof_of_memchr_return_wit_2 := SimpleC.EE.LLM_bench.Engineering.string.memchr_proof_manual.proof_of_memchr_return_wit_2

end SimpleC.EE.LLM_bench.Engineering.string.memchr_goal_check
