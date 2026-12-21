From SimpleC.EE.LLM_bench.NOIP.y2012.P1079 Require Import vigenere_cipher_goal vigenere_cipher_proof_auto vigenere_cipher_proof_manual.

Module VC_Correctness : VC_Correct.
  Include vigenere_cipher_proof_auto.
  Include vigenere_cipher_proof_manual.
End VC_Correctness.
