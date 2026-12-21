From SimpleC.EE.stdlib.glibc Require Import memmove_loops_goal memmove_loops_proof_auto memmove_loops_proof_manual.

Module VC_Correctness : VC_Correct.
  Include memmove_loops_proof_auto.
  Include memmove_loops_proof_manual.
End VC_Correctness.
