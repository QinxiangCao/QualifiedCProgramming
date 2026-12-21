import SimpleC.stdlib.glibc.memmove_loops_h_program_spec
namespace SimpleC.stdlib.glibc.memmove_loops_h_program_spec_proof
open SimpleC.SL.CNotation SimpleC.SL.SeparationLogic
theorem proof_of_mm_copy_forward_default_entail_direction_spec [programVariables : CEnv] :
  SimpleC.stdlib.glibc.memmove_loops_h_program_spec.Specs.mm_copy_forward_default_entail_direction_spec (programVariables := programVariables) := by
  sorry

def SpecProof [programVariables : CEnv] : SimpleC.stdlib.glibc.memmove_loops_h_program_spec.Specs.Spec_Correct (programVariables := programVariables) where
  proof_of_mm_copy_forward_default_entail_direction_spec := proof_of_mm_copy_forward_default_entail_direction_spec
end SimpleC.stdlib.glibc.memmove_loops_h_program_spec_proof
