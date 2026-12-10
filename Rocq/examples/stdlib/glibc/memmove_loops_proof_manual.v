From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.stdlib.glibc Require Import memmove_loops_goal memmove_lib memmove_contract_lib.
Import Snaive_C_Rules64.
Local Open Scope sac.
Ltac mm_addr := try change (sizeof(UCHAR)) with 1 in *; repeat rewrite Z.mul_1_r in *.
Ltac mm_finish := split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto; try lia; try ring].

Lemma proof_of_mm_copy_forward_safety_wit_1 : mm_copy_forward_safety_wit_1.
Proof. LLM_pre_process ltac:(lia || int_auto); mm_addr; mm_finish. Qed.

Lemma proof_of_mm_copy_forward_safety_wit_2 : mm_copy_forward_safety_wit_2.
Proof. LLM_pre_process ltac:(lia || int_auto); mm_addr; mm_finish. Qed.

Lemma proof_of_mm_copy_forward_safety_wit_3 : mm_copy_forward_safety_wit_3.
Proof. LLM_pre_process ltac:(lia || int_auto); mm_addr; mm_finish. Qed.

Lemma proof_of_mm_copy_forward_safety_wit_4 : mm_copy_forward_safety_wit_4.
Proof. LLM_pre_process ltac:(lia || int_auto); mm_addr; mm_finish. Qed.

Lemma proof_of_mm_copy_forward_safety_wit_5 : mm_copy_forward_safety_wit_5.
Proof. LLM_pre_process ltac:(lia || int_auto); mm_addr; mm_finish. Qed.

Lemma proof_of_mm_copy_forward_safety_wit_6 : mm_copy_forward_safety_wit_6.
Proof. LLM_pre_process ltac:(lia || int_auto); mm_addr; mm_finish. Qed.

Lemma proof_of_mm_copy_forward_safety_wit_7 : mm_copy_forward_safety_wit_7.
Proof. LLM_pre_process ltac:(lia || int_auto); mm_addr; mm_finish. Qed.

Lemma proof_of_mm_copy_forward_safety_wit_8 : mm_copy_forward_safety_wit_8.
Proof. LLM_pre_process ltac:(lia || int_auto); mm_addr; mm_finish. Qed.

Lemma proof_of_mm_copy_backward_safety_wit_1 : mm_copy_backward_safety_wit_1.
Proof. LLM_pre_process ltac:(lia || int_auto); mm_addr; mm_finish. Qed.

Lemma proof_of_mm_copy_backward_safety_wit_2 : mm_copy_backward_safety_wit_2.
Proof. LLM_pre_process ltac:(lia || int_auto); mm_addr; mm_finish. Qed.

Lemma proof_of_mm_copy_backward_safety_wit_3 : mm_copy_backward_safety_wit_3.
Proof. LLM_pre_process ltac:(lia || int_auto); mm_addr; mm_finish. Qed.

Lemma proof_of_mm_copy_backward_safety_wit_4 : mm_copy_backward_safety_wit_4.
Proof. LLM_pre_process ltac:(lia || int_auto); mm_addr; mm_finish. Qed.

Lemma proof_of_mm_copy_forward_entail_wit_1_1 : mm_copy_forward_entail_wit_1_1.
Proof.
 LLM_pre_process ltac:(lia || int_auto); mm_addr.
 Left.
 Exists 0. rewrite mm_snapshot_zero. mm_finish.
Qed.

Lemma proof_of_mm_copy_forward_entail_wit_2_1 : mm_copy_forward_entail_wit_2_1.
Proof.
 LLM_pre_process ltac:(lia || int_auto); mm_addr.
 subst src_2 dest_2 remaining.
 change (sizeof(UCHAR)) with 1 in *.
 repeat rewrite Z.mul_1_r in *. unfold mm_lookup in PreH1.
 replace (n-(n-i)) with i in * by ring.
 replace (n-(n-i-1)-1) with i by ring.
 rewrite <- PreH1.
 rewrite (mm_forward_step m src dest n i) by lia.
 Exists (i+1). mm_finish.
Qed.

Lemma proof_of_mm_copy_forward_return_wit_1 : mm_copy_forward_return_wit_1.
Proof.
 LLM_pre_process ltac:(lia || int_auto); mm_addr.
 replace i with n by lia. cancel.
Qed.

Lemma proof_of_mm_copy_forward_entail_wit_1_2 : mm_copy_forward_entail_wit_1_2.
Proof.
 LLM_pre_process ltac:(lia || int_auto); mm_addr.
 Right.
 Exists 0. rewrite mm_snapshot_zero. mm_finish.
Qed.

Lemma proof_of_mm_copy_forward_entail_wit_2_2 : mm_copy_forward_entail_wit_2_2.
Proof.
 LLM_pre_process ltac:(lia || int_auto); mm_addr.
 subst src_2 dest_2 remaining.
 change (sizeof(UCHAR)) with 1 in *.
 repeat rewrite Z.mul_1_r in *. unfold mm_lookup in PreH1.
 replace (n-(n-i)) with i in * by ring.
 replace (n-(n-i-1)-1) with i by ring.
 rewrite <- PreH1.
 rewrite (mm_forward_step m src dest n i) by lia.
 Exists (i+1). mm_finish.
Qed.

Lemma proof_of_mm_copy_forward_return_wit_2 : mm_copy_forward_return_wit_2.
Proof.
 LLM_pre_process ltac:(lia || int_auto); mm_addr.
 replace i with n by lia. cancel.
Qed.

Lemma proof_of_mm_copy_backward_entail_wit_1 : mm_copy_backward_entail_wit_1.
Proof.
 LLM_pre_process ltac:(lia || int_auto); mm_addr.
 rewrite Z.sub_diag, mm_snapshot_zero. mm_finish.
Qed.

Lemma proof_of_mm_copy_backward_entail_wit_2 : mm_copy_backward_entail_wit_2.
Proof.
 LLM_pre_process ltac:(lia || int_auto); mm_addr.
 subst src_2 dest_2.
 change (sizeof(UCHAR)) with 1 in *.
 repeat rewrite Z.mul_1_r in *. unfold mm_lookup in PreH1.
 replace (remaining-1+1) with remaining by ring.
 replace (src+remaining+ -1) with (src+remaining-1) in PreH1 by ring.
 replace (dest+remaining+ -1) with (dest+remaining-1) by ring.
 rewrite <- PreH1.
 rewrite (mm_backward_step m src dest n remaining) by lia.
 mm_finish.
Qed.

Lemma proof_of_mm_copy_backward_return_wit_1 : mm_copy_backward_return_wit_1.
Proof.
 LLM_pre_process ltac:(lia || int_auto); mm_addr.
 assert (remaining=0) by lia. subst remaining.
 rewrite !Z.add_0_r, Z.sub_0_r. cancel.
Qed.

Lemma proof_of_mm_copy_forward_partial_solve_wit_1_pure : mm_copy_forward_partial_solve_wit_1_pure.
Proof.
 LLM_pre_process ltac:(lia || int_auto); mm_addr.
 subst src_2 dest_2 remaining.
 change (sizeof(UCHAR)) with 1 in *. repeat rewrite Z.mul_1_r in *.
 replace (n-(n-i)) with i in * by ring.
 match goal with H : mm_access _ _ _ _ _ _ _ _ |- _ =>
   pose proof (H i ltac:(lia)) as (Hs & Hd & Hi) end.
 assert (Ready : mm_initialized (mm_snapshot m src dest i) (src+i)).
 { destruct Hi as [v Hv]. exists v.
   rewrite (mm_forward_read m src dest n i) by lia. exact Hv. }
 (split_pures; dump_pre_spatial; auto; try lia; try ring).
Qed.

Lemma proof_of_mm_copy_forward_partial_solve_wit_1_aux : mm_copy_forward_partial_solve_wit_1_aux.
Proof.
 LLM_pre_process ltac:(lia || int_auto); mm_addr.
 subst src_2 dest_2 remaining.
 change (sizeof(UCHAR)) with 1 in *. repeat rewrite Z.mul_1_r in *.
 replace (n-(n-i)) with i in * by ring.
 match goal with H : mm_access _ _ _ _ _ _ _ _ |- _ =>
   pose proof (H i ltac:(lia)) as (Hs & Hd & Hi) end.
 assert (Ready : mm_initialized (mm_snapshot m src dest i) (src+i)).
 { destruct Hi as [v Hv]. exists v.
   rewrite (mm_forward_read m src dest n i) by lia. exact Hv. }
 mm_finish.
Qed.

Lemma proof_of_mm_copy_forward_partial_solve_wit_1 : mm_copy_forward_partial_solve_wit_1.
Proof. intro; exact proof_of_mm_copy_forward_partial_solve_wit_1_aux. Qed.

Lemma proof_of_mm_copy_forward_partial_solve_wit_2_pure : mm_copy_forward_partial_solve_wit_2_pure.
Proof.
 LLM_pre_process ltac:(lia || int_auto); mm_addr.
 subst src_2 dest_2 remaining.
 change (sizeof(UCHAR)) with 1 in *. repeat rewrite Z.mul_1_r in *.
 replace (n-(n-i)) with i in * by ring.
 match goal with H : mm_access _ _ _ _ _ _ _ _ |- _ =>
   pose proof (H i ltac:(lia)) as (Hs & Hd & Hi) end.
 assert (Ready : mm_initialized (mm_snapshot m src dest i) (src+i)).
 { destruct Hi as [v Hv]. exists v.
   rewrite (mm_forward_read m src dest n i) by lia. exact Hv. }
 (split_pures; dump_pre_spatial; auto; try lia; try ring).
Qed.

Lemma proof_of_mm_copy_forward_partial_solve_wit_2_aux : mm_copy_forward_partial_solve_wit_2_aux.
Proof.
 LLM_pre_process ltac:(lia || int_auto); mm_addr.
 subst src_2 dest_2 remaining.
 change (sizeof(UCHAR)) with 1 in *. repeat rewrite Z.mul_1_r in *.
 replace (n-(n-i)) with i in * by ring.
 match goal with H : mm_access _ _ _ _ _ _ _ _ |- _ =>
   pose proof (H i ltac:(lia)) as (Hs & Hd & Hi) end.
 assert (Ready : mm_initialized (mm_snapshot m src dest i) (src+i)).
 { destruct Hi as [v Hv]. exists v.
   rewrite (mm_forward_read m src dest n i) by lia. exact Hv. }
 mm_finish.
Qed.

Lemma proof_of_mm_copy_forward_partial_solve_wit_2 : mm_copy_forward_partial_solve_wit_2.
Proof. intro; exact proof_of_mm_copy_forward_partial_solve_wit_2_aux. Qed.

Lemma proof_of_mm_copy_forward_partial_solve_wit_3_pure : mm_copy_forward_partial_solve_wit_3_pure.
Proof.
 LLM_pre_process ltac:(lia || int_auto); mm_addr.
 subst src_2 dest_2 remaining.
 change (sizeof(UCHAR)) with 1 in *. repeat rewrite Z.mul_1_r in *.
 replace (n-(n-i-1)-1) with i in * by ring.
 replace (n-(n-i)) with i in * by ring.
 match goal with H : mm_access _ _ _ _ _ _ _ _ |- _ =>
   pose proof (H i ltac:(lia)) as (Hs & Hd & Hi) end.
 (split_pures; dump_pre_spatial; auto; try lia; try ring).
Qed.

Lemma proof_of_mm_copy_forward_partial_solve_wit_3_aux : mm_copy_forward_partial_solve_wit_3_aux.
Proof.
 LLM_pre_process ltac:(lia || int_auto); mm_addr.
 subst src_2 dest_2 remaining.
 change (sizeof(UCHAR)) with 1 in *. repeat rewrite Z.mul_1_r in *.
 replace (n-(n-i-1)-1) with i in * by ring.
 replace (n-(n-i)) with i in * by ring.
 match goal with H : mm_access _ _ _ _ _ _ _ _ |- _ =>
   pose proof (H i ltac:(lia)) as (Hs & Hd & Hi) end.
 mm_finish.
Qed.

Lemma proof_of_mm_copy_forward_partial_solve_wit_3 : mm_copy_forward_partial_solve_wit_3.
Proof. intro; exact proof_of_mm_copy_forward_partial_solve_wit_3_aux. Qed.

Lemma proof_of_mm_copy_forward_partial_solve_wit_4_pure : mm_copy_forward_partial_solve_wit_4_pure.
Proof.
 LLM_pre_process ltac:(lia || int_auto); mm_addr.
 subst src_2 dest_2 remaining.
 change (sizeof(UCHAR)) with 1 in *. repeat rewrite Z.mul_1_r in *.
 replace (n-(n-i-1)-1) with i in * by ring.
 replace (n-(n-i)) with i in * by ring.
 match goal with H : mm_access _ _ _ _ _ _ _ _ |- _ =>
   pose proof (H i ltac:(lia)) as (Hs & Hd & Hi) end.
 (split_pures; dump_pre_spatial; auto; try lia; try ring).
Qed.

Lemma proof_of_mm_copy_forward_partial_solve_wit_4_aux : mm_copy_forward_partial_solve_wit_4_aux.
Proof.
 LLM_pre_process ltac:(lia || int_auto); mm_addr.
 subst src_2 dest_2 remaining.
 change (sizeof(UCHAR)) with 1 in *. repeat rewrite Z.mul_1_r in *.
 replace (n-(n-i-1)-1) with i in * by ring.
 replace (n-(n-i)) with i in * by ring.
 match goal with H : mm_access _ _ _ _ _ _ _ _ |- _ =>
   pose proof (H i ltac:(lia)) as (Hs & Hd & Hi) end.
 mm_finish.
Qed.

Lemma proof_of_mm_copy_forward_partial_solve_wit_4 : mm_copy_forward_partial_solve_wit_4.
Proof. intro; exact proof_of_mm_copy_forward_partial_solve_wit_4_aux. Qed.

Lemma proof_of_mm_copy_backward_partial_solve_wit_1_pure : mm_copy_backward_partial_solve_wit_1_pure.
Proof.
 LLM_pre_process ltac:(lia || int_auto); mm_addr.
 subst src_2 dest_2.
 change (sizeof(UCHAR)) with 1 in *. repeat rewrite Z.mul_1_r in *.
 replace (remaining-1+1) with remaining in * by ring.
 replace (src+remaining+ -1) with (src+(remaining-1)) in * by ring.
 replace (dest+remaining+ -1) with (dest+(remaining-1)) in * by ring.
 match goal with H : mm_access _ _ _ _ _ _ _ _ |- _ =>
   pose proof (H (remaining-1) ltac:(lia)) as (Hs & Hd & Hi) end.
 assert (Ready : mm_initialized (mm_snapshot m (src+remaining) (dest+remaining) (n-remaining)) (src+(remaining-1))).
 { destruct Hi as [v Hv]. exists v.
   replace (src+(remaining-1)) with (src+remaining-1) in * by ring.
   rewrite mm_backward_read by lia. exact Hv. }
 (split_pures; dump_pre_spatial; auto; try lia; try ring).
Qed.

Lemma proof_of_mm_copy_backward_partial_solve_wit_1_aux : mm_copy_backward_partial_solve_wit_1_aux.
Proof.
 LLM_pre_process ltac:(lia || int_auto); mm_addr.
 subst src_2 dest_2.
 change (sizeof(UCHAR)) with 1 in *. repeat rewrite Z.mul_1_r in *.
 replace (remaining-1+1) with remaining in * by ring.
 replace (src+remaining+ -1) with (src+(remaining-1)) in * by ring.
 replace (dest+remaining+ -1) with (dest+(remaining-1)) in * by ring.
 match goal with H : mm_access _ _ _ _ _ _ _ _ |- _ =>
   pose proof (H (remaining-1) ltac:(lia)) as (Hs & Hd & Hi) end.
 assert (Ready : mm_initialized (mm_snapshot m (src+remaining) (dest+remaining) (n-remaining)) (src+(remaining-1))).
 { destruct Hi as [v Hv]. exists v.
   replace (src+(remaining-1)) with (src+remaining-1) in * by ring.
   rewrite mm_backward_read by lia. exact Hv. }
 mm_finish.
Qed.

Lemma proof_of_mm_copy_backward_partial_solve_wit_1 : mm_copy_backward_partial_solve_wit_1.
Proof. intro; exact proof_of_mm_copy_backward_partial_solve_wit_1_aux. Qed.

Lemma proof_of_mm_copy_backward_partial_solve_wit_2_pure : mm_copy_backward_partial_solve_wit_2_pure.
Proof.
 LLM_pre_process ltac:(lia || int_auto); mm_addr.
 subst src_2 dest_2.
 change (sizeof(UCHAR)) with 1 in *. repeat rewrite Z.mul_1_r in *.
 replace (remaining-1+1) with remaining in * by ring.
 replace (src+remaining+ -1) with (src+(remaining-1)) in * by ring.
 replace (dest+remaining+ -1) with (dest+(remaining-1)) in * by ring.
 match goal with H : mm_access _ _ _ _ _ _ _ _ |- _ =>
   pose proof (H (remaining-1) ltac:(lia)) as (Hs & Hd & Hi) end.
 (split_pures; dump_pre_spatial; auto; try lia; try ring).
Qed.

Lemma proof_of_mm_copy_backward_partial_solve_wit_2_aux : mm_copy_backward_partial_solve_wit_2_aux.
Proof.
 LLM_pre_process ltac:(lia || int_auto); mm_addr.
 subst src_2 dest_2.
 change (sizeof(UCHAR)) with 1 in *. repeat rewrite Z.mul_1_r in *.
 replace (remaining-1+1) with remaining in * by ring.
 replace (src+remaining+ -1) with (src+(remaining-1)) in * by ring.
 replace (dest+remaining+ -1) with (dest+(remaining-1)) in * by ring.
 match goal with H : mm_access _ _ _ _ _ _ _ _ |- _ =>
   pose proof (H (remaining-1) ltac:(lia)) as (Hs & Hd & Hi) end.
 mm_finish.
Qed.

Lemma proof_of_mm_copy_backward_partial_solve_wit_2 : mm_copy_backward_partial_solve_wit_2.
Proof. intro; exact proof_of_mm_copy_backward_partial_solve_wit_2_aux. Qed.

Lemma proof_of_mm_copy_forward_default_entail_direction_spec : mm_copy_forward_default_entail_direction_spec.
Proof.
 LLM_pre_process ltac:(lia || int_auto); Intros.
 Exists b1 n1 b2 n2 m.
 match goal with H : mm_forward_ok _ _ _ |- _ => destruct H as [Hdir|Hdir] end.
 - Left.
   split_pure_spatial.
   + apply sepcon_cancel_res_emp. apply (proj1 (derivable1_wand_sepcon_adjoint _ _ _)). cancel (UCharArray.mixed_full b1 n1 (mm_cells b1 n1 (mm_snapshot m src dest n))). cancel (UCharArray.mixed_full b2 n2 (mm_cells b2 n2 (mm_snapshot m src dest n))). cancel.
   + split_pures; dump_pre_spatial; auto.
 - Right.
   split_pure_spatial.
   + apply sepcon_cancel_res_emp. apply (proj1 (derivable1_wand_sepcon_adjoint _ _ _)). cancel (UCharArray.mixed_full b1 n1 (mm_cells b1 n1 (mm_snapshot m src dest n))). cancel (UCharArray.mixed_full b2 n2 (mm_cells b2 n2 (mm_snapshot m src dest n))). cancel.
   + split_pures; dump_pre_spatial; auto; rewrite sizeof_uchar; lia.
Qed.
