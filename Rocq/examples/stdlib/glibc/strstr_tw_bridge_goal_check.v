(* Generated with the manual-only policy in scripts/generation_tasks.py.
   Every VC, including automatic obligations, is checked from manual. *)
From SimpleC.EE.stdlib.glibc Require Import strstr_tw_bridge_goal strstr_tw_bridge_proof_manual.

Module VC_Correctness : VC_Correct.
  Include strstr_tw_bridge_proof_manual.
End VC_Correctness.
