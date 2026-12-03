From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Engineering.string Require Import memory_goal.
From SimpleC.EE.LLM_bench.Engineering.string Require Import memory_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Local Open Scope sac.

Lemma proof_of_memcpy_entail_wit_1 : memcpy_entail_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  sep_apply_l_atomic (CharArray.undef_full_to_undef_seg dest n).
  change (sublist 0 0 bytes) with (@nil Z).
  rewrite (CharArray.full_empty dest 0).
  split_pure_spatial.
  - cancel (CharArray.undef_seg dest 0 n).
    cancel (CharArray.full src n bytes).
  - split_pures; dump_pre_spatial; try lia; try assumption.
Qed.

Lemma proof_of_memcpy_entail_wit_2 : memcpy_entail_wit_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  replace (sublist 0 (i + 1) bytes)
    with (sublist 0 i bytes ++ Znth i bytes 0 :: nil).
  2: {
    rewrite (sublist_split 0 (i + 1) i bytes) by lia.
    rewrite (sublist_single 0 i bytes) by lia.
    reflexivity.
  }
  split_pure_spatial.
  - cancel (CharArray.full dest (i + 1)
      (sublist 0 i bytes ++ Znth i bytes 0 :: nil)).
    cancel (CharArray.undef_seg dest (i + 1) n).
    cancel (CharArray.full src n bytes).
  - split_pures; dump_pre_spatial; try lia; try assumption.
Qed.

Lemma proof_of_memcpy_return_wit_1 : memcpy_return_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hi : i = n) by lia.
  subst i.
  assert (HlenZ : Zlength bytes = n) by lia.
  rewrite (sublist_self bytes n) by exact (eq_sym HlenZ).
  rewrite (CharArray.undef_seg_empty dest n).
  split_pure_spatial.
  - cancel (CharArray.full dest n bytes).
    cancel (CharArray.full src n bytes).
  - split_pures; dump_pre_spatial; reflexivity.
Qed.

Lemma proof_of_memmove_entail_wit_1_1_split_goal_spatial : memmove_entail_wit_1_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  assert (Hs : src0 = base + source) by lia. rewrite Hs, char_buffer_seg_view.
  rewrite memmove_content_zero by lia. cancel.
Qed.

Lemma proof_of_memmove_entail_wit_1_1 : memmove_entail_wit_1_1.
Proof.
  aggressive_pre_process.
  all: first [Goal_apply proof_of_memmove_entail_wit_1_1_split_goal_spatial].
Qed.

Lemma proof_of_memmove_entail_wit_1_2_split_goal_1 : memmove_entail_wit_1_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_memmove_entail_wit_1_2_split_goal_spatial : memmove_entail_wit_1_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  subst dest src n.
  sep_apply_l_atomic (CharArray.undef_full_to_undef_seg dest0 n0).
  cancel.
Qed.

Lemma proof_of_memmove_entail_wit_1_2 : memmove_entail_wit_1_2.
Proof.
  aggressive_pre_process.
  all: first [Goal_apply proof_of_memmove_entail_wit_1_2_split_goal_1 | Goal_apply proof_of_memmove_entail_wit_1_2_split_goal_spatial].
Qed.

Lemma proof_of_memmove_entail_wit_2_1_split_goal_1 : memmove_entail_wit_2_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial. replace (i - -source) with (source + i) by lia.
  apply memmove_content_outside; lia.
Qed.

Lemma proof_of_memmove_entail_wit_2_1_split_goal_spatial : memmove_entail_wit_2_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  try subst src0; try subst dest0.
  rewrite !char_buffer_seg_view.
  cancel.
Qed.

Lemma proof_of_memmove_entail_wit_2_1 : memmove_entail_wit_2_1.
Proof.
  aggressive_pre_process.
  all: first [Goal_apply proof_of_memmove_entail_wit_2_1_split_goal_1 | Goal_apply proof_of_memmove_entail_wit_2_1_split_goal_spatial].
Qed.

Lemma proof_of_memmove_entail_wit_3_1_split_goal_spatial : memmove_entail_wit_3_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  try subst src0; try subst dest0.
  rewrite !char_buffer_seg_view.
  subst value. rewrite ascii_Znth_cast by (assumption || lia).
  replace (i - -destination) with (destination + i) by lia.
  pose proof (memmove_content_forward_step memory source destination i
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hstep.
  rewrite memmove_content_outside in Hstep by lia.
  rewrite Hstep. cancel.
Qed.

Lemma proof_of_memmove_entail_wit_3_1 : memmove_entail_wit_3_1.
Proof.
  aggressive_pre_process.
  all: first [Goal_apply proof_of_memmove_entail_wit_3_1_split_goal_spatial].
Qed.

Lemma proof_of_memmove_entail_wit_3_2_split_goal_1 : memmove_entail_wit_3_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  subst value. rewrite ascii_Znth_cast by (assumption || lia).
  rewrite (sublist_split 0 (i + 1) i bytes) by lia.
  rewrite (sublist_single 0 i bytes) by lia. reflexivity.
Qed.

Lemma proof_of_memmove_entail_wit_3_2 : memmove_entail_wit_3_2.
Proof.
  aggressive_pre_process.
  all: first [Goal_apply proof_of_memmove_entail_wit_3_2_split_goal_1].
Qed.

Lemma proof_of_memmove_entail_wit_4_1_split_goal_spatial : memmove_entail_wit_4_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  subst n.
  assert (Hs : src0 = base + source) by lia. rewrite Hs, char_buffer_seg_view.
  replace (n0 - n0) with 0 by lia. rewrite memmove_content_zero by lia.
  cancel.
Qed.

Lemma proof_of_memmove_entail_wit_4_1 : memmove_entail_wit_4_1.
Proof.
  aggressive_pre_process.
  all: first [Goal_apply proof_of_memmove_entail_wit_4_1_split_goal_spatial].
Qed.

Lemma proof_of_memmove_entail_wit_4_2_split_goal_1 : memmove_entail_wit_4_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial. apply Zsublist_nil; lia.
Qed.

Lemma proof_of_memmove_entail_wit_4_2_split_goal_spatial : memmove_entail_wit_4_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  subst dest src n.
  sep_apply_l_atomic (CharArray.undef_full_to_undef_seg dest0 n0).
  cancel.
Qed.

Lemma proof_of_memmove_entail_wit_4_2 : memmove_entail_wit_4_2.
Proof.
  aggressive_pre_process.
  all: first [Goal_apply proof_of_memmove_entail_wit_4_2_split_goal_1 | Goal_apply proof_of_memmove_entail_wit_4_2_split_goal_spatial].
Qed.

Lemma proof_of_memmove_entail_wit_5_1_split_goal_1 : memmove_entail_wit_5_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial. replace (i - 1 - -source) with (source + (i - 1)) by lia.
  apply memmove_content_outside; lia.
Qed.

Lemma proof_of_memmove_entail_wit_5_1_split_goal_spatial : memmove_entail_wit_5_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  try subst src0; try subst dest0.
  rewrite !char_buffer_seg_view.
  replace (i - 1 + 1) with i by lia. cancel.
Qed.

Lemma proof_of_memmove_entail_wit_5_1 : memmove_entail_wit_5_1.
Proof.
  aggressive_pre_process.
  all: first [Goal_apply proof_of_memmove_entail_wit_5_1_split_goal_1 | Goal_apply proof_of_memmove_entail_wit_5_1_split_goal_spatial].
Qed.

Lemma proof_of_memmove_entail_wit_5_2_split_goal_spatial : memmove_entail_wit_5_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  replace (i - 1 + 1) with i by lia.
  reflexivity.
Qed.

Lemma proof_of_memmove_entail_wit_5_2 : memmove_entail_wit_5_2.
Proof.
  aggressive_pre_process.
  all: first [Goal_apply proof_of_memmove_entail_wit_5_2_split_goal_spatial].
Qed.

Lemma proof_of_memmove_entail_wit_6_1_split_goal_spatial : memmove_entail_wit_6_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  try subst src0; try subst dest0.
  rewrite !char_buffer_seg_view.
  subst value. rewrite ascii_Znth_cast by (assumption || lia).
  replace (i - -destination) with (destination + i) by lia.
  pose proof (memmove_content_backward_step memory source destination n0 (i + 1)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hstep.
  rewrite memmove_content_outside in Hstep by lia.
  replace (i + 1 - 1) with i in Hstep by lia.
  rewrite Hstep. cancel.
Qed.

Lemma proof_of_memmove_entail_wit_6_1 : memmove_entail_wit_6_1.
Proof.
  aggressive_pre_process.
  all: first [Goal_apply proof_of_memmove_entail_wit_6_1_split_goal_spatial].
Qed.

Lemma proof_of_memmove_entail_wit_6_2_split_goal_spatial : memmove_entail_wit_6_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  subst value. rewrite ascii_Znth_cast by (assumption || lia).
  rewrite (sublist_split i n0 (i + 1) bytes) by lia.
  rewrite (sublist_single 0 i bytes) by lia. cbn [app].
  rewrite CharArray.full_unfold, CharArray.seg_0_shift.
  replace (dest0 + i * sizeof(CHAR) + 1 * sizeof(CHAR)) with
    (dest0 + (i + 1) * sizeof(CHAR)) by lia.
  replace (n0 - i - 1) with (n0 - (i + 1)) by lia.
  unfold CharArray.full, CharArray.seg, store_array. repeat cancel.
  all: try (replace (dest0 + i * sizeof(CHAR) + 0 * sizeof(CHAR)) with
    (dest0 + i * sizeof(CHAR)) by lia).
  all: LLM_pre_process ltac:(lia || nia || int_auto).
Qed.

Lemma proof_of_memmove_entail_wit_6_2 : memmove_entail_wit_6_2.
Proof.
  aggressive_pre_process.
  all: first [Goal_apply proof_of_memmove_entail_wit_6_2_split_goal_spatial].
Qed.

Lemma proof_of_memmove_return_wit_1_split_goal_spatial : memmove_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  subst src0. rewrite char_buffer_seg_view.
  replace i with n0 by lia. cancel.
Qed.

Lemma proof_of_memmove_return_wit_1 : memmove_return_wit_1.
Proof.
  aggressive_pre_process.
  all: first [Goal_apply proof_of_memmove_return_wit_1_split_goal_spatial].
Qed.

Lemma proof_of_memmove_return_wit_2_split_goal_spatial : memmove_return_wit_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  replace i with n0 by lia. rewrite sublist_self by lia. cancel.
Qed.

Lemma proof_of_memmove_return_wit_2 : memmove_return_wit_2.
Proof.
  aggressive_pre_process.
  all: first [Goal_apply proof_of_memmove_return_wit_2_split_goal_spatial].
Qed.

Lemma proof_of_memmove_return_wit_3_split_goal_spatial : memmove_return_wit_3_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  subst src0. rewrite char_buffer_seg_view.
  replace i with 0 by lia. rewrite !Z.add_0_r, Z.sub_0_r. cancel.
Qed.

Lemma proof_of_memmove_return_wit_3 : memmove_return_wit_3.
Proof.
  aggressive_pre_process.
  all: first [Goal_apply proof_of_memmove_return_wit_3_split_goal_spatial].
Qed.

Lemma proof_of_memmove_return_wit_4_split_goal_spatial : memmove_return_wit_4_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  replace i with 0 by lia. rewrite sublist_self by lia.
  replace (dest0 + 0 * sizeof(CHAR)) with dest0 by lia.
  rewrite Z.sub_0_r. cancel.
Qed.

Lemma proof_of_memmove_return_wit_4 : memmove_return_wit_4.
Proof.
  aggressive_pre_process.
  all: first [Goal_apply proof_of_memmove_return_wit_4_split_goal_spatial].
Qed.

Lemma proof_of_memset_entail_wit_1 : memset_entail_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  sep_apply_l_atomic (CharArray.undef_full_to_undef_seg s n).
  unfold repeat_Z.
  simpl.
  rewrite (CharArray.full_empty s 0).
  split_pure_spatial.
  - cancel (CharArray.undef_seg s 0 n).
  - split_pures; dump_pre_spatial; try lia; try assumption.
Qed.

Lemma proof_of_memset_entail_wit_2 : memset_entail_wit_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite repeat_Z_tail.
  split_pure_spatial.
  - cancel (CharArray.full s (i + 1) (repeat_Z c i ++ c :: nil)).
    cancel (CharArray.undef_seg s (i + 1) n).
  - split_pures; dump_pre_spatial; try lia; try assumption.
  - lia.
Qed.

Lemma proof_of_memset_return_wit_1 : memset_return_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hi : i = n) by lia.
  subst i.
  rewrite (CharArray.undef_seg_empty s n).
  split_pure_spatial.
  - cancel (CharArray.full s n (repeat_Z c n)).
  - split_pures; dump_pre_spatial; reflexivity.
Qed.
