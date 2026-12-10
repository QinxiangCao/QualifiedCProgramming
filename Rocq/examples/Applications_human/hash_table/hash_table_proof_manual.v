From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.hash_table Require Import hash_table_def.
From SimpleC.EE.Applications_human.hash_table Require Import hash_table_goal.
From SimpleC.EE.Applications_human.hash_table Require Import hash_table_proof_auto.
Import naive_C_Rules.
From SimpleC.EE.Applications_human.hash_table Require Import hash_table_lib.
Local Open Scope sac.

From SimpleC.EE.Applications_human.hash_table Require Import
  hash_table_proof_manual1 hash_table_proof_manual2 hash_table_proof_manual3.

Include hash_table_proof_manual1.
Include hash_table_proof_manual2.
Include hash_table_proof_manual3.

Lemma proof_of_ht_init_default_entail_key_eq_is_eq :
  ht_init_default_entail_key_eq_is_eq.
Proof.
  LLM_pre_process ltac:(auto).
  Exists K V storeK storeV (@eq K) key_hash.
  entailer_with ltac:(idtac).
  - wand_elim; cancel.
  - unfold key_eq_hash_compatible.
    intros a b E. now subst b.
  - unfold key_eq_equiv. typeclasses eauto.
Qed.

Lemma proof_of_ht_add_default_entail_key_eq_is_eq :
  ht_add_default_entail_key_eq_is_eq.
Proof.
  LLM_pre_process ltac:(auto).
  Exists K V storeK storeV (@eq K) m k v.
  entailer_with ltac:(idtac).
  wand_elim; cancel.
Qed.

Lemma proof_of_ht_find_default_entail_key_eq_is_eq :
  ht_find_default_entail_key_eq_is_eq.
Proof.
  LLM_pre_process ltac:(auto).
  Exists K V storeK storeV (@eq K) m k.
  entailer_with ltac:(idtac).
  wand_elim; cancel.
Qed.

Lemma proof_of_ht_remove_default_entail_key_eq_is_eq :
  ht_remove_default_entail_key_eq_is_eq.
Proof.
  LLM_pre_process ltac:(auto).
  Exists K V storeK storeV (@eq K) m k.
  entailer_with ltac:(idtac).
  wand_elim; cancel.
Qed.
