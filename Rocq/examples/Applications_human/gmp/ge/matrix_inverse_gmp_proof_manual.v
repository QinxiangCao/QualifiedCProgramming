From SimpleC.Verification Require Import VCPrelude.
From AUXLib Require Import Idents.
From SimpleC.EE.Applications_human.gmp.ge Require Import matrix_inverse_gmp_goal.
From SimpleC.EE.Applications_human.gmp.ge Require Import matrix_inverse_gmp_proof_auto.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Require Import SimpleC.EE.Applications_human.gmp.ge.ge_gmp_lib.
Local Open Scope sac.
#[local] Existing Instance matrix_inverse_gmp_c_program.ProgramCEnv.

Lemma proof_of_matrix_inverse_gmp_return_wit_1 : matrix_inverse_gmp_return_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  destruct (PreH4 PreH1) as [Bres [Hrep Hsuccess]].
  Exists linv2 laug2 lx2 Bres.
  split_pure_spatial.
  - cancel (store_Z p zp).
    cancel (mpz_array a (n * n) la).
    cancel (mpz_array inv (n * n) linv2).
    cancel (mpz_array aug (n * (n + 1)) laug2).
    cancel (mpz_array x n lx2).
  - split_pures; dump_pre_spatial;
      try assumption; try reflexivity.
Qed.
