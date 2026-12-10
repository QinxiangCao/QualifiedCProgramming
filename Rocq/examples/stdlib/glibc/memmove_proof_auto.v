From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.stdlib.glibc Require Import memmove_goal.
Import Snaive_C_Rules64.
Require Import SimpleC.EE.stdlib.glibc.memmove_lib.
Require Import SimpleC.EE.stdlib.glibc.memmove_contract_lib.
Local Open Scope sac.

Lemma proof_of_memmove_safety_wit_1 : memmove_safety_wit_1.
Proof. Admitted.

Lemma proof_of_memmove_safety_wit_2 : memmove_safety_wit_2.
Proof. Admitted.

Lemma proof_of_memmove_safety_wit_3 : memmove_safety_wit_3.
Proof. Admitted.

Lemma proof_of_memmove_return_wit_1 : memmove_return_wit_1.
Proof. Admitted.

Lemma proof_of_memmove_return_wit_2 : memmove_return_wit_2.
Proof. Admitted.

Lemma proof_of_memmove_partial_solve_wit_1 : memmove_partial_solve_wit_1.
Proof. Admitted.

Lemma proof_of_memmove_partial_solve_wit_2 : memmove_partial_solve_wit_2.
Proof. Admitted.

