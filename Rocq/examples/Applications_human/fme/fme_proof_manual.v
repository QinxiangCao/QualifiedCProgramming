From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.fme Require Import fme_goal.
Import naive_C_Rules.
From SimpleC.EE.Applications_human.fme Require Import fme_lib.
Import naive_C_Rules.
Local Open Scope sac.

Require Import SimpleC.EE.Applications_human.fme.fme_proof_manual1.
Require Import SimpleC.EE.Applications_human.fme.fme_proof_manual2.
Require Import SimpleC.EE.Applications_human.fme.fme_proof_manual3.
Require Import SimpleC.EE.Applications_human.fme.fme_proof_manual4.

Include SimpleC.EE.Applications_human.fme.fme_proof_manual1.
Include SimpleC.EE.Applications_human.fme.fme_proof_manual2.
Include SimpleC.EE.Applications_human.fme.fme_proof_manual3.
Include SimpleC.EE.Applications_human.fme.fme_proof_manual4.

Lemma proof_of_generate_new_constr_safety_wit_26 : generate_new_constr_safety_wit_26.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold in_int_range in PreH6.
  split_pures.
  all: dump_pre_spatial.
  all: specialize (PreH6 i_2 ltac:(lia)).
  all: lia.
Qed.
