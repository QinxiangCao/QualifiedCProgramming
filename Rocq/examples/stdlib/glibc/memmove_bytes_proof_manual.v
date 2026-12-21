From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.stdlib.glibc Require Import memmove_bytes_goal memmove_lib.
Import Snaive_C_Rules64.
Local Open Scope sac.

Ltac mm_addr := repeat rewrite sizeof_uchar in *; repeat rewrite Z.mul_1_r in *.

Lemma proof_of_mm_load_byte_entail_wit_1 : mm_load_byte_entail_wit_1.
Proof.
 LLM_pre_process ltac:(lia || int_auto). mm_addr.
 destruct PreH4 as [v Hv]. destruct PreH3 as [H1|H2].
 - Right. Exists v.
   sep_apply_l_atomic (mm_extract_byte b1 n1 m p v H1 Hv).
   split_pure_spatial; [cancel|].
   split_pures; dump_pre_spatial; try assumption; try lia.
   replace (p + -b1) with (p-b1) by ring.
   rewrite mm_cells_nth by lia. replace (b1+(p-b1)) with p by ring. exact Hv.
 - Left. Exists v.
   sep_apply_l_atomic (mm_extract_byte b2 n2 m p v H2 Hv).
   split_pure_spatial; [cancel|].
   split_pures; dump_pre_spatial; try assumption; try lia.
   replace (p + -b2) with (p-b2) by ring.
   rewrite mm_cells_nth by lia. replace (b2+(p-b2)) with p by ring. exact Hv.
Qed.

Lemma proof_of_mm_load_byte_return_wit_1 : mm_load_byte_return_wit_1.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 prop_apply (store_uchar_range p v). Intros.
 sep_apply_l_atomic (mm_restore_byte b1 n1 m p v ltac:(lia) PreH1).
 split_pure_spatial; [cancel | split_pures; dump_pre_spatial; first [assumption | lia | int_auto]].
Qed.

Lemma proof_of_mm_load_byte_return_wit_2 : mm_load_byte_return_wit_2.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 prop_apply (store_uchar_range p v). Intros.
 sep_apply_l_atomic (mm_restore_byte b2 n2 m p v ltac:(lia) PreH1).
 split_pure_spatial; [cancel | split_pures; dump_pre_spatial; first [assumption | lia | int_auto]].
Qed.

Lemma proof_of_mm_store_byte_entail_wit_1 : mm_store_byte_entail_wit_1.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 destruct PreH3 as [H1|H2].
 - Left.
   sep_apply_l_atomic (mm_extract_writable b1 n1 m p H1). split_pure_spatial; [cancel | split_pures; dump_pre_spatial; first [assumption | lia | int_auto]].
 - Right.
   sep_apply_l_atomic (mm_extract_writable b2 n2 m p H2). split_pure_spatial; [cancel | split_pures; dump_pre_spatial; first [assumption | lia | int_auto]].
Qed.

Lemma proof_of_mm_store_byte_return_wit_1 : mm_store_byte_return_wit_1.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 assert (E : mm_cells b2 n2 (mm_write m p (Some value)) = mm_cells b2 n2 m).
 { destruct (Z.eq_dec n2 0) as [->|Hnz]; [reflexivity|].
   apply mm_cells_write_outside; [lia|]. unfold mm_separated in PreH3; lia. }
 rewrite E.
 sep_apply_l_atomic (mm_restore_written b1 n1 m p value ltac:(lia)). cancel.
Qed.

Lemma proof_of_mm_store_byte_return_wit_2 : mm_store_byte_return_wit_2.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 assert (E : mm_cells b1 n1 (mm_write m p (Some value)) = mm_cells b1 n1 m).
 { destruct (Z.eq_dec n1 0) as [->|Hnz]; [reflexivity|].
   apply mm_cells_write_outside; [lia|]. unfold mm_separated in PreH3; lia. }
 rewrite E.
 sep_apply_l_atomic (mm_restore_written b2 n2 m p value ltac:(lia)). cancel.
Qed.
