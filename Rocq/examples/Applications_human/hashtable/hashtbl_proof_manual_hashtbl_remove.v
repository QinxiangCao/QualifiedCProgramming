From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.hashtable Require Import hashtbl_goal.
From SimpleC.EE.Applications_human.hashtable Require Import hashtbl_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.hashtable.hashtbl_lib.
Local Open Scope sac.

Require Import SimpleC.EE.Applications_human.hashtable.hashtbl_proof_manual_hashtbl_remove1.
Require Import SimpleC.EE.Applications_human.hashtable.hashtbl_proof_manual_hashtbl_remove2.

Include SimpleC.EE.Applications_human.hashtable.hashtbl_proof_manual_hashtbl_remove1.
Include SimpleC.EE.Applications_human.hashtable.hashtbl_proof_manual_hashtbl_remove2.
