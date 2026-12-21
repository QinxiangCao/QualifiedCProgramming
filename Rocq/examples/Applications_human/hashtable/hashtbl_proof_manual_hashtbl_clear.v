From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.hashtable Require Import hashtbl_goal.
From SimpleC.EE.Applications_human.hashtable Require Import hashtbl_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.hashtable.hashtbl_lib.
Local Open Scope sac.
#[local] Existing Instance hashtbl_c_program.ProgramCEnv.

Lemma proof_of_hashtbl_clear_entail_wit_1 : hashtbl_clear_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (PtrArray.full_Zlength h_bucks 211 lh).
  Intros_p Hlength.
  assert (Hbounds0 : 0 <= 0 < Zlength lh) by lia.
  destruct
    (proj2 (PreH3 0 (Znth 0 lh 0))
      (conj Hbounds0 eq_refl))
    as [li Hbucket].
  assert (Hnonnegative :
    forall a value, b a = Some value -> 0 <= a).
  { intros a [head bucket] Hlookup.
    destruct (proj1 (PreH3 a head)) as [Hbounds _].
    { exists bucket.
      exact Hlookup. }
    lia. }
  assert (Hremaining :
    remaining_after_bucket_index m1_node m1_node 0).
  { unfold remaining_after_bucket_index.
    intros k p.
    split.
    - intro Hlookup.
      split; [exact Hlookup |].
      pose proof (Z.mod_pos_bound (hash_string k) NBUCK).
      unfold NBUCK in *.
      lia.
    - intros [Hlookup _].
      exact Hlookup. }
  sep_apply
    (PtrArray.full_split_to_missing_i
      h_bucks 0 211 lh 0 ltac:(lia)).
  sep_apply
    (store_map_split store_sll 0
      (Znth 0 lh 0, li) b Hbucket).
  simpl store_sll.
  sep_apply
    (store_map_missing_zero_to_missing_first__clear_setup
      (addr * list addr) store_sll b Hnonnegative).
  prop_apply_p
    (sll_nodup__clear_transition (Znth 0 lh 0) li).
  Intros_p Hnodup.
  prop_apply_p
    (store_name_map_injective_all__clear_transition m1_node).
  Intros_p Hinjective.
  destruct
    (bucket_key_list_exists_remaining__clear_transition
      m1_node m1_node b 0 (Znth 0 lh 0) li
      Hinjective Hnodup PreH4 Hremaining Hbucket)
    as [ks Hcurrent].
  pose proof (proj1 Hcurrent) as Hkeys.
  Exists m1_node m1_node li (Znth 0 lh 0) lh b l ks top h_bucks.
  split_pure_spatial.
  - normalize; sepcon_right_assoc; cbv delta [addr]; sepcon_right_assoc; repeat cancel; LLM_pre_process ltac:(lia || int_auto).
  - split_pures.
    all: dump_pre_spatial.
    all: first [assumption | lia].
Qed.

Lemma proof_of_hashtbl_clear_entail_wit_2 : hashtbl_clear_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof
    (clear_next_bucket_or_finish__clear_transition
      h_bucks buck_i m1_node m_rem i lh b li ks_i
      ltac:(unfold NBUCK; lia) PreH5 PreH6 PreH7 PreH11) as Hclear.
  unfold NBUCK in Hclear.
  assert (Hreframe :
    PtrArray.full h_bucks 211
      (replace_Znth i 0 (replace_Znth i buck_i lh)) **
    (store_map store_name (KP.remove_keys m_rem ks_i) **
     (store_map store_uint m2 **
      (&(h # struct "hashtbl" ->ₛ "top") # Ptr |-> top **
       (dll top 0 l **
        (&(h # struct "hashtbl" ->ₛ "bucks") # Ptr |-> h_bucks **
         store_map_missing_first_i_Z store_sll b i))))) |--
    ((PtrArray.full h_bucks 211
        (replace_Znth i 0 (replace_Znth i buck_i lh)) **
      store_map store_name (KP.remove_keys m_rem ks_i)) **
     store_map_missing_first_i_Z store_sll b i) **
    (store_map store_uint m2 **
     (&(h # struct "hashtbl" ->ₛ "top") # Ptr |-> top **
      (dll top 0 l **
       &(h # struct "hashtbl" ->ₛ "bucks") # Ptr |-> h_bucks)))).
  { normalize; sepcon_right_assoc; cbv delta [addr]; sepcon_right_assoc; repeat cancel; LLM_pre_process ltac:(lia || int_auto). }
  rewrite Hreframe.
  rewrite Hclear.
  Split.
  - Intros next_buck next_li next_keys.
    rename H into Hnext.
    Left.
    Exists m1_node (KP.remove_keys m_rem ks_i) next_li next_buck (replace_Znth i 0 lh)
      (fun j => if Z.eq_dec j i then Some (0, li) else b j) l next_keys top h_bucks.
    split_pure_spatial.
    + normalize; cbv delta [addr]; sepcon_right_assoc; repeat cancel; LLM_pre_process ltac:(lia || int_auto).
    + destruct Hnext as [Hcontain [Hrepr [Hremaining [Hbounds Hcurrent]]]].
      destruct Hbounds as [Hlo Hhi].
      pose proof Hcurrent as Hcurrent_full.
      destruct Hcurrent as [Hkeys Hcurrent_rest].
      repeat split_pures.
      all: dump_pre_spatial.
      all: try assumption.
      all: lia.
  - Intros_p Hfinish.
    Right.
    Exists m1_node (KP.remove_keys m_rem ks_i) (replace_Znth i 0 lh)
      (fun j => if Z.eq_dec j i then Some (0, li) else b j) l top h_bucks.
    split_pure_spatial.
    + normalize; cbv delta [addr]; sepcon_right_assoc; repeat cancel; LLM_pre_process ltac:(lia || int_auto).
    + destruct Hfinish as [Hcontain [Hrepr [Hremaining Hbound]]].
      repeat split_pures.
      all: dump_pre_spatial.
      all: try assumption.
      all: lia.
Qed.

Lemma proof_of_hashtbl_clear_return_wit_1 : hashtbl_clear_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists m1_node l m_rem top.
  split_pure_spatial.
  - sepcon_right_assoc; cbv delta [addr]; sepcon_right_assoc; repeat cancel; LLM_pre_process ltac:(lia || int_auto).
  - split_pures.
    + dump_pre_spatial.
      assumption.
    + dump_pre_spatial.
      apply
        (remaining_after_ge_nbuck__clear_final
          m1_node m_rem i).
      * unfold NBUCK.
        lia.
      * assumption.
Qed.

Lemma proof_of_hashtbl_clear_which_implies_wit_1 : hashtbl_clear_which_implies_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold store_hash_skeleton.
  Intros m1_node l lh top h_bucks b.
  unfold NBUCK, NULL.
  Exists m1_node lh h_bucks b l top.
  split_pure_spatial.
  - normalize; sepcon_right_assoc; cbv delta [addr]; sepcon_right_assoc; repeat cancel; LLM_pre_process ltac:(lia || int_auto).
  - split_pures.
    all: dump_pre_spatial.
    all: assumption.
Qed.
