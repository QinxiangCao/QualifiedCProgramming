From SimpleC.Verification Require Import VCPrelude.
From AUXLib Require Import Idents.
From SimpleC.EE.Applications_human.gmp.ge Require Import gauss_solve_mod_gmp_goal.
From SimpleC.EE.Applications_human.gmp.ge Require Import gauss_solve_mod_gmp_proof_auto.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Require Import SimpleC.EE.Applications_human.gmp.ge.ge_gmp_lib.
Local Open Scope sac.

From SimpleC.EE.Applications_human.gmp.ge Require Import gauss_solve_mod_gmp_proof_manual_part1.
From SimpleC.EE.Applications_human.gmp.ge Require Import gauss_solve_mod_gmp_proof_manual_part2.

Include SimpleC.EE.Applications_human.gmp.ge.gauss_solve_mod_gmp_proof_manual_part1.
Include SimpleC.EE.Applications_human.gmp.ge.gauss_solve_mod_gmp_proof_manual_part2.
