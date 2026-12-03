From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_abs_add_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_abs_add_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac.

Require Import SimpleC.EE.Applications_human.gmp.minigmp.mpz_abs_add_proof_manual1.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.mpz_abs_add_proof_manual2.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.mpz_abs_add_proof_manual3.

Include SimpleC.EE.Applications_human.gmp.minigmp.mpz_abs_add_proof_manual1.
Include SimpleC.EE.Applications_human.gmp.minigmp.mpz_abs_add_proof_manual2.
Include SimpleC.EE.Applications_human.gmp.minigmp.mpz_abs_add_proof_manual3.
