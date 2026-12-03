From SimpleC.EE.QCP_demos_tutorial Require Import func_ptr_goal func_ptr_proof_auto func_ptr_proof_manual.

Module VC_Correctness : VC_Correct.
  Include func_ptr_proof_auto.
  Include func_ptr_proof_manual.
End VC_Correctness.
