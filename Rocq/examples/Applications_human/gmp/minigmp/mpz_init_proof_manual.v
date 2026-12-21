From SimpleC.Verification Require Import VCPrelude.
From AUXLib Require Import Idents.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_init_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_init_proof_auto.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_init_c_program.

Lemma proof_of_mpz_init_return_wit_1 : mpz_init_return_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold store_Z_dummy.
  cancel (&( x # struct "__mpz_struct" ->ₛ "_mp_alloc") # Int |-> 0).
  cancel (&( x # struct "__mpz_struct" ->ₛ "_mp_size") # Int |-> 0).
  cancel (&( x # struct "__mpz_struct" ->ₛ "_mp_d") # Ptr |-> &( "mpz_dummy_limb")).
Qed.

Lemma proof_of_mpz_init_dummy_entail_abs : mpz_init_dummy_entail_abs.
Proof.
  LLM_pre_process ltac:(int_auto).
  cancel (&( x # struct "__mpz_struct" ->ₛ "_mp_alloc") # Int |->_).
  cancel (&( x # struct "__mpz_struct" ->ₛ "_mp_size") # Int |->_).
  cancel (&( x # struct "__mpz_struct" ->ₛ "_mp_d") # Ptr |->_).
  apply derivable1_wand_sepcon_adjoint.
  sep_apply (store_Z_dummy_to_store_Z_0 x (&( "mpz_dummy_limb" ))).
  cancel.
Qed.
