import SimpleC.stdlib.glibc.available_proof_auto
import SimpleC.stdlib.glibc.available_proof_manual

namespace SimpleC.stdlib.glibc.available_goal_check

open SimpleC.stdlib.glibc.available_proof_auto
open SimpleC.stdlib.glibc.available_proof_manual

open SimpleC.SL.CNotation SimpleC.SL.SeparationLogic SimpleC.SL.CommonAssertion

def VC_Correctness [programVariables : CEnv] : SimpleC.stdlib.glibc.available_goal.VC_Correct (programVariables := programVariables) where
  proof_of_available_safety_wit_1 := SimpleC.stdlib.glibc.available_proof_auto.proof_of_available_safety_wit_1
  proof_of_available_safety_wit_2 := SimpleC.stdlib.glibc.available_proof_auto.proof_of_available_safety_wit_2
  proof_of_available_return_wit_1 := SimpleC.stdlib.glibc.available_proof_auto.proof_of_available_return_wit_1
  proof_of_available_return_wit_2 := SimpleC.stdlib.glibc.available_proof_auto.proof_of_available_return_wit_2
  proof_of_available_return_wit_3 := SimpleC.stdlib.glibc.available_proof_auto.proof_of_available_return_wit_3
  proof_of_available_partial_solve_wit_1 := SimpleC.stdlib.glibc.available_proof_auto.proof_of_available_partial_solve_wit_1

end SimpleC.stdlib.glibc.available_goal_check
