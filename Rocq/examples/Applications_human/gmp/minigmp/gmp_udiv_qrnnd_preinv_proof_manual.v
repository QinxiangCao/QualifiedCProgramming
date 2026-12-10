From SimpleC.Verification Require Import VCPrelude.
From AUXLib Require Import Idents.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_udiv_qrnnd_preinv_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_udiv_qrnnd_preinv_proof_auto.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac.

Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_udiv_qrnnd_preinv_proof_manual1.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_udiv_qrnnd_preinv_proof_manual2.

Include SimpleC.EE.Applications_human.gmp.minigmp.gmp_udiv_qrnnd_preinv_proof_manual1.
Include SimpleC.EE.Applications_human.gmp.minigmp.gmp_udiv_qrnnd_preinv_proof_manual2.
