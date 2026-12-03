From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpn_sub_n_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpn_sub_n_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac.

Require Import SimpleC.EE.Applications_human.gmp.minigmp.mpn_sub_n_proof_manual1.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.mpn_sub_n_proof_manual2.

Include SimpleC.EE.Applications_human.gmp.minigmp.mpn_sub_n_proof_manual1.
Include SimpleC.EE.Applications_human.gmp.minigmp.mpn_sub_n_proof_manual2.
