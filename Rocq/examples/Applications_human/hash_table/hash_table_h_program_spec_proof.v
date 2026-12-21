From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.hash_table Require Import hash_table_h_program_spec.
From SimpleC.EE.Applications_human.hash_table Require Import hash_table_lib.
Import naive_C_Rules.
Local Open Scope sac.

Module SpecProof <: hash_table_h_program_spec.Specs.Spec_Correct.

Section WithCEnv.
Context {CEnv : CNotation.CEnv}.

Lemma proof_of_ht_remove_default_entail_key_eq_is_eq :
    @hash_table_h_program_spec.Specs.ht_remove.ht_remove_default_entail_key_eq_is_eq CEnv.
Proof.
  LLM_pre_process ltac:(auto).
  intros until removed. Intros.
  Exists K V storeK storeV (@eq K) m k.
  entailer_with ltac:(idtac).
  wand_elim; cancel.
Qed.

Lemma proof_of_ht_find_default_entail_key_eq_is_eq :
    @hash_table_h_program_spec.Specs.ht_find.ht_find_default_entail_key_eq_is_eq CEnv.
Proof.
  LLM_pre_process ltac:(auto).
  intros until valid. Intros.
  Exists K V storeK storeV (@eq K) m k.
  entailer_with ltac:(idtac).
  wand_elim; cancel.
Qed.

Lemma proof_of_ht_add_default_entail_key_eq_is_eq :
    @hash_table_h_program_spec.Specs.ht_add.ht_add_default_entail_key_eq_is_eq CEnv.
Proof.
  LLM_pre_process ltac:(auto).
  intros until val. Intros.
  Exists K V storeK storeV (@eq K) m k v.
  entailer_with ltac:(idtac).
  wand_elim; cancel.
Qed.

Lemma proof_of_ht_init_default_entail_key_eq_is_eq :
    @hash_table_h_program_spec.Specs.ht_init.ht_init_default_entail_key_eq_is_eq CEnv.
Proof.
  LLM_pre_process ltac:(auto).
  intros until value_free. Intros.
  Exists K V storeK storeV (@eq K) key_hash.
  entailer_with ltac:(idtac).
  - wand_elim; cancel.
  - unfold key_eq_hash_compatible. intros a b ->. reflexivity.
  - unfold key_eq_equiv. typeclasses eauto.
Qed.

End WithCEnv.
End SpecProof.
