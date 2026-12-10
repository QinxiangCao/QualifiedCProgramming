From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.stdlib.glibc Require Import memmove_goal memmove_contract_lib memmove_loops_proof_manual.
Import Snaive_C_Rules64.
Local Open Scope sac.
Ltac mm_addr := try change (sizeof(UCHAR)) with 1 in *; repeat rewrite Z.mul_1_r in *.

Lemma proof_of_memmove_safety_wit_1 : memmove_safety_wit_1.
Proof. LLM_pre_process ltac:(lia || int_auto); entailer!. Qed.

Lemma proof_of_memmove_safety_wit_2 : memmove_safety_wit_2.
Proof. LLM_pre_process ltac:(lia || int_auto); entailer!. Qed.

Lemma proof_of_memmove_safety_wit_3 : memmove_safety_wit_3.
Proof. LLM_pre_process ltac:(lia || int_auto); entailer!. Qed.

Lemma proof_of_memmove_return_wit_1 : memmove_return_wit_1.
Proof. LLM_pre_process ltac:(lia || int_auto); entailer!. Qed.

Lemma proof_of_memmove_return_wit_2 : memmove_return_wit_2.
Proof. LLM_pre_process ltac:(lia || int_auto); entailer!. Qed.

Lemma proof_of_memmove_return_wit_3 : memmove_return_wit_3.
Proof. LLM_pre_process ltac:(lia || int_auto); subst n; rewrite mm_snapshot_zero; entailer!. Qed.

Lemma proof_of_memmove_return_wit_4 : memmove_return_wit_4.
Proof. LLM_pre_process ltac:(lia || int_auto); subst n; rewrite mm_snapshot_zero; entailer!. Qed.

Lemma proof_of_memmove_partial_solve_wit_1_pure : memmove_partial_solve_wit_1_pure.
Proof.
 unfold memmove_partial_solve_wit_1_pure; left; intros; mm_addr.
 assert (Hd : mm_forward_ok src dest n) by (apply mm_direction_forward; try assumption; try lia).
 entailer!.
Qed.

Lemma proof_of_memmove_partial_solve_wit_1 : memmove_partial_solve_wit_1.
Proof. unfold memmove_partial_solve_wit_1, memmove_partial_solve_wit_1_aux; intros; mm_addr.
 assert (Hd : mm_forward_ok src dest n) by (apply (mm_direction_forward src dest n); try assumption; try lia).
 entailer!. Qed.

Lemma proof_of_memmove_partial_solve_wit_2_pure : memmove_partial_solve_wit_2_pure.
Proof.
 unfold memmove_partial_solve_wit_2_pure; left; intros; mm_addr.
 assert (Hd : src<=dest) by (apply (mm_direction_backward src dest n); try assumption; try lia).
 entailer!.
Qed.

Lemma proof_of_memmove_partial_solve_wit_2 : memmove_partial_solve_wit_2.
Proof. unfold memmove_partial_solve_wit_2, memmove_partial_solve_wit_2_aux; intros; mm_addr.
 assert (Hd : src<=dest) by (apply (mm_direction_backward src dest n); try assumption; try lia).
 entailer!. Qed.

Lemma proof_of_memmove_byte_memory_spec_entail_empty_copy : memmove_byte_memory_spec_entail_empty_copy.
Proof.
 unfold memmove_byte_memory_spec_entail_empty_copy; intros; Intros; subst n.
 Exists 0 0 0 0 (fun _ : Z => @None Z).
 Left.
 rewrite !mm_cells_empty, !UCharArray.mixed_full_empty.
 split_pure_spatial.
 - Intros_r retval.
   apply (proj1 (derivable1_wand_sepcon_adjoint _ _ _)); rewrite !UCharArray.mixed_full_empty; entailer!.
 - split_pures; dump_pre_spatial; auto; unfold mm_separated, mm_access; intros; try lia; auto.
Qed.

Lemma proof_of_memmove_byte_memory_spec_entail_same_range : memmove_byte_memory_spec_entail_same_range.
Proof.
 unfold memmove_byte_memory_spec_entail_same_range; intros; Intros; subst dest.
 Exists src n 0 0 (mm_initial src xs).
 Right.
 rewrite !mm_cells_empty, !UCharArray.mixed_full_empty.
 split_pure_spatial.
 - apply sepcon_cancel_end.
   + sep_apply (mm_heap_initial src n xs ltac:(lia) ltac:(lia)); entailer!.
   + Intros_r retval. apply (proj1 (derivable1_wand_sepcon_adjoint _ _ _)); rewrite !UCharArray.mixed_full_empty; Intros.
     sep_apply (mm_snapshot_target src src n xs ltac:(lia) ltac:(lia)); entailer!.
 - split_pures; dump_pre_spatial; auto; try lia.
   + unfold mm_separated; auto.
   + unfold mm_access, mm_in, mm_initialized. intros i Hi. repeat split; try (left; lia).
     exists (Znth i xs 0). apply mm_initial_inside; lia.
Qed.

Lemma proof_of_memmove_byte_memory_spec_entail_left_overlap : memmove_byte_memory_spec_entail_left_overlap.
Proof.
 unfold memmove_byte_memory_spec_entail_left_overlap; intros; Intros; mm_addr.
 
 subst src.
 Exists dest (n+h) 0 0 (mm_initial (dest+h) xs).
 Right.
 rewrite !mm_cells_empty, !UCharArray.mixed_full_empty.
 split_pure_spatial.
 - apply sepcon_cancel_end.
   + sep_apply (mm_heap_initial (dest+h) n xs ltac:(lia) ltac:(lia)).
     sep_apply (mm_heap_undef (dest+h) xs dest h ltac:(lia) ltac:(lia)).
     replace n with (n+h-h) at 1 2 by ring.
     sep_apply (mm_heap_merge dest (n+h) h (mm_initial (dest+h) xs) ltac:(lia)); entailer!.
   + Intros_r retval. apply (proj1 (derivable1_wand_sepcon_adjoint _ _ _)).
     rewrite !UCharArray.mixed_full_empty. Intros.
     sep_apply (mm_heap_split dest (n+h) n (mm_snapshot (mm_initial (dest+h) xs) (dest+h) dest n) ltac:(lia)).
     sep_apply (mm_snapshot_target (dest+h) dest n xs ltac:(lia) ltac:(lia)).
     replace (n+h-n) with h by ring.
     pose proof (mm_snapshot_source_slice (dest+h) dest n xs (n-h) n ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as E.
     replace (dest+h+(n-h)) with (dest+n) in E by ring.
     replace (n-(n-h)) with h in E by ring.
     sep_apply E. entailer!.
 - split_pures; dump_pre_spatial; auto; try lia.
   + unfold mm_separated; auto.
   + unfold mm_access, mm_in, mm_initialized. intros i Hi. repeat split; try (left; lia).
     exists (Znth i xs 0). apply mm_initial_inside; lia.
Qed.

Lemma proof_of_memmove_byte_memory_spec_entail_right_overlap : memmove_byte_memory_spec_entail_right_overlap.
Proof.
 unfold memmove_byte_memory_spec_entail_right_overlap; intros; Intros; mm_addr.
 
 subst dest.
 Exists src (n+h) 0 0 (mm_initial src xs).
 Right.
 rewrite !mm_cells_empty, !UCharArray.mixed_full_empty.
 split_pure_spatial.
 - apply sepcon_cancel_end.
   + sep_apply (mm_heap_initial src n xs ltac:(lia) ltac:(lia)).
     sep_apply (mm_heap_undef src xs (src+n) h ltac:(lia) ltac:(lia)).
     replace h with (n+h-n) at 1 2 by ring.
     sep_apply (mm_heap_merge src (n+h) n (mm_initial src xs) ltac:(lia)); entailer!.
   + Intros_r retval. apply (proj1 (derivable1_wand_sepcon_adjoint _ _ _)).
     rewrite !UCharArray.mixed_full_empty. Intros.
     sep_apply (mm_heap_split src (n+h) h (mm_snapshot (mm_initial src xs) src (src+h) n) ltac:(lia)).
     replace (n+h-h) with n by ring.
     sep_apply (mm_snapshot_target src (src+h) n xs ltac:(lia) ltac:(lia)).
     pose proof (mm_snapshot_source_slice src (src+h) n xs 0 h ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as E.
     rewrite Z.add_0_r, Z.sub_0_r in E. sep_apply E. entailer!.
 - split_pures; dump_pre_spatial; auto; try lia.
   + unfold mm_separated; auto.
   + unfold mm_access, mm_in, mm_initialized. intros i Hi. repeat split; try (left; lia).
     exists (Znth i xs 0). apply mm_initial_inside; lia.
Qed.

Lemma proof_of_memmove_byte_memory_spec_entail_separated : memmove_byte_memory_spec_entail_separated.
Proof.
 unfold memmove_byte_memory_spec_entail_separated; intros; Intros; mm_addr.
 
 sep_apply (mm_full_disjoint src dest n xs). Intros.
 assert (Hdisj : src+n<=dest \/ dest+n<=src).
 { match goal with H : mm_separated _ _ _ _ |- _ => unfold mm_separated in H end. lia. }
 Exists src n dest n (mm_initial src xs).
 Right.
 split_pure_spatial.
 - apply sepcon_cancel_end.
   + sep_apply (mm_heap_initial src n xs ltac:(lia) ltac:(lia)).
     sep_apply (mm_heap_undef src xs dest n ltac:(lia) ltac:(lia)); entailer!.
   + Intros_r retval. apply (proj1 (derivable1_wand_sepcon_adjoint _ _ _)). Intros.
     sep_apply (mm_snapshot_target src dest n xs ltac:(lia) ltac:(lia)).
     pose proof (mm_snapshot_source_slice src dest n xs 0 n ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as E.
     rewrite Z.add_0_r, Z.sub_0_r, sublist_self in E by lia. sep_apply E. entailer!.
 - split_pures; dump_pre_spatial; auto; try lia.
   unfold mm_access, mm_in, mm_initialized. intros i Hi. repeat split; try (left; lia); try (right; lia).
   exists (Znth i xs 0). apply mm_initial_inside; lia.
Qed.

Lemma proof_of_mm_copy_forward_default_entail_direction_spec :
 memmove_goal.mm_copy_forward_default_entail_direction_spec.
Proof. exact memmove_loops_proof_manual.proof_of_mm_copy_forward_default_entail_direction_spec. Qed.
