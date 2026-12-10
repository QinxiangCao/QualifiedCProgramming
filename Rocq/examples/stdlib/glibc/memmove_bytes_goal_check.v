(* Generated with the manual-only policy in scripts/generation_tasks.py.
   Every VC, including automatic obligations, is checked from manual. *)
From SimpleC.EE.stdlib.glibc Require Import memmove_bytes_goal memmove_bytes_proof_manual.

Module VC_Correctness : VC_Correct.
  Include memmove_bytes_proof_manual.
End VC_Correctness.
