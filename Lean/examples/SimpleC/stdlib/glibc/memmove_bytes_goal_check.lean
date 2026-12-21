import SimpleC.stdlib.glibc.memmove_bytes_proof_auto
import SimpleC.stdlib.glibc.memmove_bytes_proof_manual

namespace SimpleC.stdlib.glibc.memmove_bytes_goal_check

open SimpleC.stdlib.glibc.memmove_bytes_proof_auto
open SimpleC.stdlib.glibc.memmove_bytes_proof_manual

open SimpleC.SL.CNotation SimpleC.SL.SeparationLogic SimpleC.SL.CommonAssertion

def VC_Correctness [programVariables : CEnv] : SimpleC.stdlib.glibc.memmove_bytes_goal.VC_Correct (programVariables := programVariables) where
  proof_of_mm_load_byte_entail_wit_1 := SimpleC.stdlib.glibc.memmove_bytes_proof_manual.proof_of_mm_load_byte_entail_wit_1
  proof_of_mm_load_byte_return_wit_1 := SimpleC.stdlib.glibc.memmove_bytes_proof_manual.proof_of_mm_load_byte_return_wit_1
  proof_of_mm_load_byte_return_wit_2 := SimpleC.stdlib.glibc.memmove_bytes_proof_manual.proof_of_mm_load_byte_return_wit_2
  proof_of_mm_store_byte_entail_wit_1 := SimpleC.stdlib.glibc.memmove_bytes_proof_manual.proof_of_mm_store_byte_entail_wit_1
  proof_of_mm_store_byte_return_wit_1 := SimpleC.stdlib.glibc.memmove_bytes_proof_manual.proof_of_mm_store_byte_return_wit_1
  proof_of_mm_store_byte_return_wit_2 := SimpleC.stdlib.glibc.memmove_bytes_proof_manual.proof_of_mm_store_byte_return_wit_2

end SimpleC.stdlib.glibc.memmove_bytes_goal_check
