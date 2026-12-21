Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.stdlib.glibc Require Import horspool_memmem_rel_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.stdlib.glibc.horspool_memmem_rel_lib.
Local Open Scope monad.
Local Open Scope sac.


Lemma proof_of_hp_hash2_entail_wit_1 : hp_hash2_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia).
  subst pointer. split_pure_spatial.
  - rewrite <- UCharArray.seg_shift.
    replace (index + (0 - index)) with 0 by lia.
    replace (index + (length - index)) with length by lia.
    apply UCharArray.full_to_seg.
  - split_pures; dump_pre_spatial; auto.
Qed.

Lemma proof_of_hp_hash2_return_wit_1 : hp_hash2_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia).
  subst pointer. split_pure_spatial.
  - sep_apply_l_atomic
      (UCharArray.seg_to_full (base + index * sizeof(UCHAR))
        (0 - index) (length - index) bytes).
    replace (base + index * sizeof(UCHAR) + (0 - index) * sizeof(UCHAR))
      with base by ring.
    replace (length - index - (0 - index)) with length by ring. cancel.
  - split_pures; dump_pre_spatial.
    + unfold hp_hash_at, hp_hash.
      replace (0 - (0 - index)) with index by lia.
      replace (-1 - (0 - index)) with (index - 1) by lia.
      rewrite unsigned_unsigned_sub_r by lia.
      rewrite Z.shiftl_mul_pow2 by lia.
      rewrite Z.rem_mod_nonneg by
        (try lia; apply (proj1 (unsigned_Lastnbits_range _ 64 ltac:(lia)))).
      unfold unsigned_last_nbits. change 256 with (2^8).
      rewrite <- Pow2Mod_less by lia. f_equal. ring.
    + apply Z.rem_nonneg; [lia | apply (proj1 (unsigned_Lastnbits_range _ 64 ltac:(lia)))].
    + apply (proj2 (Z.rem_bound_pos _ 256
        (proj1 (unsigned_Lastnbits_range _ 64 ltac:(lia))) ltac:(lia))).
Qed.

Lemma proof_of_horspool_memmem_refinement_entail_wit_2 : horspool_memmem_refinement_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia).
  Exists (repeat_Z 0 256).
  split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto; try lia].
  unfold hp_table_prefix, repeat_Z. split; [reflexivity |].
  intros hash Hr. rewrite Znth_repeat. unfold hp_rightmost.
  repeat split; auto; intros; lia.
Qed.

Lemma proof_of_horspool_memmem_refinement_entail_wit_3 : horspool_memmem_refinement_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia).
  Exists (replace_Znth retval i table).
  split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto; try lia].
  destruct PreH28 as [Hlen Htab]. split.
  - rewrite Zlength_replace_Znth. exact Hlen.
  - intros hash Hr. destruct (Z.eq_dec hash retval) as [->|Hne].
    + rewrite Znth_replace_Znth_Same by lia.
      unfold hp_rightmost. repeat split; auto; try lia; intros; lia.
    + rewrite Znth_replace_Znth_Diff by lia.
      specialize (Htab hash Hr). unfold hp_rightmost in Htab |- *.
      destruct Htab as [Hb [Hv Hmax]]. split; [lia |].
      split; [exact Hv |]. intros j Hj Hhash.
      destruct (Z.eq_dec j i); [subst; congruence | apply Hmax; auto; lia].
Qed.

Lemma proof_of_horspool_memmem_refinement_entail_wit_4 : horspool_memmem_refinement_entail_wit_4.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Ei : i = m1) by lia. subst i.
  pose proof (proj2 PreH31 retval (conj PreH5 PreH6)) as [Hb _].
  assert (Hv : unsigned_last_nbits (Znth retval table 0) 64 = Znth retval table 0)
    by (unfold unsigned_last_nbits; apply Z.mod_small; cbn; lia).
  rewrite Hv.
  assert (Hs : unsigned_last_nbits (m1 - Znth retval table 0) 64 =
               m1 - Znth retval table 0)
    by (unfold unsigned_last_nbits; apply Z.mod_small; cbn; lia).
  rewrite Hs.
  Exists (replace_Znth retval_2 m1 table) 0.
  split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto; try lia].
  - unfold hp_table_final. exists table.
    replace (needleoff + ne_len - 1) with (needleoff + m1) by lia.
    rewrite <- PreH23. split; [exact PreH31 | split; congruence].
  - unfold hp_filter_offset. intros; lia.
  - unfold hp_no_match_before. intros; lia.
Qed.

Lemma proof_of_horspool_memmem_refinement_entail_wit_5 : horspool_memmem_refinement_entail_wit_5.
Proof.
  LLM_pre_process ltac:(lia).
  Exists table (position + m1).
  replace (position + m1 - m1) with position by lia.
  split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto; try lia; try ring].
Qed.

Lemma proof_of_horspool_memmem_refinement_entail_wit_6 : horspool_memmem_refinement_entail_wit_6.
Proof.
  LLM_pre_process ltac:(lia).
  Exists table (position + m1).
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
    + unfold hp_search_from in PreH16 at 1; prog_nf in PreH16.
      unfold_loop in PreH16; prog_nf in PreH16.
      unfold hp_search_body in PreH16 at 1; prog_nf in PreH16.
      safe_choice_r PreH16. safe_choice_r PreH16; [|lia].
      prog_nf in PreH16.
      apply safeExec_any_bind with (a := position + m1 - m1) in PreH16.
      prog_nf in PreH16. safe_step PreH16.
      * unfold continue in PreH16 at 1; prog_nf in PreH16. exact PreH16.
      * unfold hp_valid_skip. split; [lia|]. intros c Hc.
        eapply (hp_endpoint_skip bytes hayoff hs_len needleoff ne_len table shift1 position tmp); eauto; try lia.
        rewrite <- PreH18; exact PreH32.
    + replace (position + m1 - m1) with (position - tmp) by lia.
      eapply hp_endpoint_skip; eauto; try lia.
      rewrite <- PreH18; exact PreH32.
Qed.

Lemma proof_of_horspool_memmem_refinement_entail_wit_7 : horspool_memmem_refinement_entail_wit_7.
Proof.
  LLM_pre_process ltac:(lia).
  Exists table position. split_pure_spatial; [cancel|].
  split_pures; dump_pre_spatial; auto; try lia.
  all: try solve [rewrite PreH1; f_equal; f_equal; lia].
  all: destruct PreH23 as (internal & (Hlen & Hp) & Hshift & ->);
    specialize (Hp retval ltac:(lia)); destruct Hp as (Hb & _);
    destruct (Z.eq_dec (hp_hash_at bytes (needleoff + ne_len - 1)) retval) as [He|He].
  all: try solve [rewrite He, Znth_replace_Znth_Same by lia; lia].
  all: rewrite Znth_replace_Znth_Diff; try lia; try assumption;
    rewrite Hlen; unfold hp_hash_at, hp_hash; apply Z.mod_pos_bound; lia.
Qed.

Lemma proof_of_horspool_memmem_refinement_entail_wit_8_1 : horspool_memmem_refinement_entail_wit_8_1.
Proof.
  LLM_pre_process ltac:(lia).
  Exists table (position - tmp).
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
    + destruct (Z.eq_dec tmp m1) as [->|Hne]; [exact PreH15|].
      unfold hp_search_from in PreH15 at 1; prog_nf in PreH15.
      unfold_loop in PreH15; prog_nf in PreH15.
      unfold hp_search_body in PreH15 at 1; prog_nf in PreH15.
      safe_choice_r PreH15. safe_choice_r PreH15; [|lia].
      prog_nf in PreH15.
      apply safeExec_any_bind with (a := position - tmp) in PreH15.
      prog_nf in PreH15. safe_step PreH15.
      * unfold continue in PreH15 at 1; prog_nf in PreH15. exact PreH15.
      * unfold hp_valid_skip. split; [lia|]. intros c Hc.
        eapply (hp_endpoint_skip bytes hayoff hs_len needleoff ne_len table shift1 position tmp); eauto; try lia.
        rewrite <- PreH17; exact PreH31.
    + eapply hp_endpoint_skip; eauto; try lia.
      rewrite <- PreH17; exact PreH31.
    + intros E; split; [lia|].
      replace (hayoff + (position - tmp) + m1) with (hayoff + position) by lia.
      replace (needleoff + m1) with (needleoff + ne_len - 1) by lia.
      destruct PreH21 as (internal & (Hlen & Hp) & Hshift & Et).
      rewrite Et in PreH30.
      destruct (Z.eq_dec (hp_hash_at bytes (needleoff + ne_len - 1)) (hp_hash_at bytes (hayoff + position))) as [He|He]; [symmetry; exact He|].
      assert (Bh : 0 <= hp_hash_at bytes (hayoff + position) < 256) by (unfold hp_hash_at, hp_hash; apply Z.mod_pos_bound; lia).
      assert (Bn : 0 <= hp_hash_at bytes (needleoff + ne_len - 1) < 256) by (unfold hp_hash_at, hp_hash; apply Z.mod_pos_bound; lia).
      rewrite Znth_replace_Znth_Diff in PreH30 by (try rewrite Hlen; auto).
      specialize (Hp _ Bh). destruct Hp as (Hb & _). lia.
Qed.

Lemma proof_of_horspool_memmem_refinement_entail_wit_8_2 : horspool_memmem_refinement_entail_wit_8_2.
Proof.
  LLM_pre_process ltac:(lia).
  Exists table (position - tmp).
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
    + unfold hp_search_from in PreH16 at 1; prog_nf in PreH16.
      unfold_loop in PreH16; prog_nf in PreH16.
      unfold hp_search_body in PreH16 at 1; prog_nf in PreH16.
      safe_choice_r PreH16. safe_choice_r PreH16; [|lia].
      prog_nf in PreH16.
      apply safeExec_any_bind with (a := position - tmp) in PreH16.
      prog_nf in PreH16. safe_step PreH16.
      * unfold continue in PreH16 at 1; prog_nf in PreH16. exact PreH16.
      * unfold hp_valid_skip. split; [lia|]. intros c Hc.
        eapply (hp_endpoint_skip bytes hayoff hs_len needleoff ne_len table shift1 position tmp); eauto; try lia.
        rewrite <- PreH18; exact PreH32.
    + eapply hp_endpoint_skip; eauto; try lia.
      rewrite <- PreH18; exact PreH32.
Qed.

Lemma proof_of_horspool_memmem_refinement_entail_wit_9_1 : horspool_memmem_refinement_entail_wit_9_1.
Proof.
  LLM_pre_process ltac:(lia).
  Exists table position. split_pure_spatial; [cancel|].
  specialize (PreH37 ltac:(lia)). destruct PreH37 as [Hguard Hhash].
  assert (Hmiss : ~ hp_match_at bytes hayoff hs_len needleoff ne_len position).
  { eapply hp_memcmp_failure_excludes_match with (offset := 0) (count := m1) (result := retval); try lia; try exact PreH2.
    replace (hayoff + position + 0) with (hs + (-base) * sizeof(UCHAR)) by lia.
    replace (needleoff + 0) with needleoff by lia. exact PreH3. }
  assert (Hskip : hp_no_match_before bytes hayoff hs_len needleoff ne_len (position + shift1)).
  { eapply hp_tail_aligned_mismatch_skip; eauto. rewrite <- PreH23.
    replace (needleoff + ne_len - 1) with (needleoff + m1) by lia. exact Hhash. }
  split_pures; dump_pre_spatial; auto; try lia.
  - unfold hp_search_from in PreH21 at 1; prog_nf in PreH21.
    unfold_loop in PreH21; prog_nf in PreH21.
    unfold hp_search_body in PreH21 at 1; prog_nf in PreH21.
    safe_choice_r PreH21. safe_choice_r PreH21. prog_nf in PreH21.
    apply safeExec_any_bind with (a := position + shift1) in PreH21.
    prog_nf in PreH21. safe_step PreH21.
    + unfold continue in PreH21 at 1; prog_nf in PreH21; exact PreH21.
    + unfold hp_valid_skip; split; [lia|]. intros c Hc; apply Hskip; lia.
  - unfold hp_filter_offset; lia.
Qed.

Lemma proof_of_horspool_memmem_refinement_entail_wit_9_2 : horspool_memmem_refinement_entail_wit_9_2.
Proof.
  LLM_pre_process ltac:(lia).
  Exists table position. split_pure_spatial; [cancel|].
  specialize (PreH37 ltac:(lia)). destruct PreH37 as [Hguard Hhash].
  assert (Hmiss : ~ hp_match_at bytes hayoff hs_len needleoff ne_len position).
  { eapply hp_memcmp_failure_excludes_match with (offset := 0) (count := m1) (result := retval); try lia; try exact PreH2.
    replace (hayoff + position + 0) with (hs + (-base) * sizeof(UCHAR)) by lia.
    replace (needleoff + 0) with needleoff by lia. exact PreH3. }
  assert (Hskip : hp_no_match_before bytes hayoff hs_len needleoff ne_len (position + shift1)).
  { eapply hp_tail_aligned_mismatch_skip; eauto. rewrite <- PreH23.
    replace (needleoff + ne_len - 1) with (needleoff + m1) by lia. exact Hhash. }
  split_pures; dump_pre_spatial; auto; try lia.
  - unfold hp_search_from in PreH21 at 1; prog_nf in PreH21.
    unfold_loop in PreH21; prog_nf in PreH21.
    unfold hp_search_body in PreH21 at 1; prog_nf in PreH21.
    safe_choice_r PreH21. safe_choice_r PreH21. prog_nf in PreH21.
    apply safeExec_any_bind with (a := position + shift1) in PreH21.
    prog_nf in PreH21. safe_step PreH21.
    + unfold continue in PreH21 at 1; prog_nf in PreH21; exact PreH21.
    + unfold hp_valid_skip; split; [lia|]. intros c Hc; apply Hskip; lia.
  - unfold hp_filter_offset; lia.
Qed.

Lemma proof_of_horspool_memmem_refinement_entail_wit_9_3 : horspool_memmem_refinement_entail_wit_9_3.
Proof.
  LLM_pre_process ltac:(lia).
  Exists table position. split_pure_spatial.
  - cancel.
  - assert (Et : tmp = m1) by lia.
    destruct (PreH41 Et) as [Bound Tail].
    assert (Mismatch : ~ hp_match_at bytes hayoff hs_len needleoff ne_len position).
    { eapply hp_memcmp_failure_excludes_match with (offset := 0) (count := m1) (result := retval_2); try lia.
      replace (hayoff + position + 0) with (hs + (-base) * sizeof(UCHAR)) by lia.
      replace (needleoff + 0) with needleoff by lia.
      exact PreH3. }
    assert (Before : hp_no_match_before bytes hayoff hs_len needleoff ne_len (position + shift1)).
    { eapply hp_tail_aligned_mismatch_skip; eauto.
      replace (needleoff + ne_len - 1) with (needleoff + m1) by lia.
      rewrite <- PreH27. exact Tail. }
    split_pures; try (dump_pre_spatial; assumption).
    + unfold hp_search_from in PreH25 at 1. prog_nf in PreH25.
      unfold_loop in PreH25. prog_nf in PreH25.
      unfold hp_search_body in PreH25 at 1. prog_nf in PreH25.
      safe_choice_r PreH25. safe_choice_r PreH25.
      prog_nf in PreH25.
      apply safeExec_any_bind with (a := position + shift1) in PreH25.
      prog_nf in PreH25. apply safeExec_test_bind in PreH25.
      2: { unfold hp_valid_skip. split; [lia | intros c HC; apply Before; lia]. }
      unfold continue in PreH25 at 1. prog_nf in PreH25.
      dump_pre_spatial. exact PreH25.
    + dump_pre_spatial. unfold hp_filter_offset in *.
      specialize (PreH34 ltac:(lia)). lia.
Qed.

Lemma proof_of_horspool_memmem_refinement_entail_wit_9_4 : horspool_memmem_refinement_entail_wit_9_4.
Proof.
  LLM_pre_process ltac:(lia).
  Exists table position. split_pure_spatial.
  - cancel.
  - assert (Et : tmp = m1) by lia.
    destruct (PreH41 Et) as [Bound Tail].
    assert (Mismatch : ~ hp_match_at bytes hayoff hs_len needleoff ne_len position).
    { eapply hp_memcmp_failure_excludes_match with (offset := 0) (count := m1) (result := retval_2); try lia.
      replace (hayoff + position + 0) with (hs + (-base) * sizeof(UCHAR)) by lia.
      replace (needleoff + 0) with needleoff by lia.
      exact PreH3. }
    assert (Before : hp_no_match_before bytes hayoff hs_len needleoff ne_len (position + shift1)).
    { eapply hp_tail_aligned_mismatch_skip; eauto.
      replace (needleoff + ne_len - 1) with (needleoff + m1) by lia.
      rewrite <- PreH27. exact Tail. }
    split_pures; try (dump_pre_spatial; assumption).
    + unfold hp_search_from in PreH25 at 1. prog_nf in PreH25.
      unfold_loop in PreH25. prog_nf in PreH25.
      unfold hp_search_body in PreH25 at 1. prog_nf in PreH25.
      safe_choice_r PreH25. safe_choice_r PreH25.
      prog_nf in PreH25.
      apply safeExec_any_bind with (a := position + shift1) in PreH25.
      prog_nf in PreH25. apply safeExec_test_bind in PreH25.
      2: { unfold hp_valid_skip. split; [lia | intros c HC; apply Before; lia]. }
      unfold continue in PreH25 at 1. prog_nf in PreH25.
      dump_pre_spatial. exact PreH25.
    + dump_pre_spatial. unfold hp_filter_offset in *.
      specialize (PreH34 ltac:(lia)). lia.
Qed.

Lemma proof_of_horspool_memmem_refinement_entail_wit_9_5 : horspool_memmem_refinement_entail_wit_9_5.
Proof.
  LLM_pre_process ltac:(lia).
  Exists table position. split_pure_spatial.
  - cancel.
  - assert (Et : tmp = m1) by lia.
    destruct (PreH36 Et) as [Bound Tail].
    assert (Mismatch : ~ hp_match_at bytes hayoff hs_len needleoff ne_len position).
    { pose proof (PreH29 ltac:(lia)) as Off.
      eapply hp_memcmp_failure_excludes_match with (offset := offset) (count := 8) (result := retval); try lia.
      replace (hayoff + position + offset) with (hs + (-base + offset) * sizeof(UCHAR)) by lia.
      exact PreH2. }
    assert (Before : hp_no_match_before bytes hayoff hs_len needleoff ne_len (position + shift1)).
    { eapply hp_tail_aligned_mismatch_skip; eauto.
      replace (needleoff + ne_len - 1) with (needleoff + m1) by lia.
      rewrite <- PreH22. exact Tail. }
    split_pures; try (dump_pre_spatial; assumption).
    + unfold hp_search_from in PreH20 at 1. prog_nf in PreH20.
      unfold_loop in PreH20. prog_nf in PreH20.
      unfold hp_search_body in PreH20 at 1. prog_nf in PreH20.
      safe_choice_r PreH20. safe_choice_r PreH20.
      prog_nf in PreH20.
      apply safeExec_any_bind with (a := position + shift1) in PreH20.
      prog_nf in PreH20. apply safeExec_test_bind in PreH20.
      2: { unfold hp_valid_skip. split; [lia | intros c HC; apply Before; lia]. }
      unfold continue in PreH20 at 1. prog_nf in PreH20.
      dump_pre_spatial. exact PreH20.
Qed.

Lemma proof_of_horspool_memmem_refinement_entail_wit_10_1 : horspool_memmem_refinement_entail_wit_10_1.
Proof.
  LLM_pre_process ltac:(lia).
  Exists table (position + shift1).
  split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto; try lia; try ring].
Qed.

(* Provided by proof_auto.
Lemma proof_of_horspool_memmem_refinement_entail_wit_10_2 : horspool_memmem_refinement_entail_wit_10_2.
Proof.
unfold horspool_memmem_refinement_entail_wit_10_2; left; intros.
  Exists table_2 position_2.
  split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto; try lia; try ring].
Qed.
*)

Lemma proof_of_horspool_memmem_refinement_return_wit_1 : horspool_memmem_refinement_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia).
  split_pure_spatial.
  - cancel.
  -
    match goal with H : safeExec _ _ _ |- _ =>
      unfold hp_search_from in H at 1; prog_nf in H;
      unfold_loop in H; prog_nf in H;
      unfold hp_search_body in H at 1; prog_nf in H;
      safe_choice_l H;
      [ unfold break in H at 1; prog_nf in H; dump_pre_spatial; exact H | lia ]
    end.
Qed.

Lemma proof_of_horspool_memmem_refinement_return_wit_2 : horspool_memmem_refinement_return_wit_2.
Proof.
  LLM_pre_process ltac:(lia).
split_pure_spatial.
- cancel.
- dump_pre_spatial.
  assert (Etmp : tmp = m1) by lia.
  destruct (PreH36 Etmp) as [Hfit Hhash].
  assert (Ehs : hs + (-base) * sizeof(UCHAR) = hayoff + position) by lia.
  unfold hp_memcmp_result in PreH2. pose proof ((proj1 PreH2) PreH1) as Hcmp.
  rewrite Ehs in Hcmp.
  assert (Hb : forall z, 0 <= Znth z bytes 0 < 256).
  { unfold hp_inputs in PreH19. destruct PreH19 as (_ & _ & _ & _ & _ & _ & _ & _ & Hall).
    intro z. unfold Znth. destruct (lt_dec (Z.to_nat z) (List.length bytes)).
    - pose proof (proj1 (Forall_nth _ _) Hall _ 0 l) as Hz. cbn beta in Hz. lia.
    - rewrite nth_overflow by lia. lia. }
  assert (Hmatch : hp_match_at bytes hayoff hs_len needleoff ne_len position).
  { unfold hp_match_at. repeat split; try lia. intros i Hi.
    destruct (Z_lt_ge_dec i m1).
    - apply Hcmp; lia.
    - assert (Ei : i = m1) by lia. subst i.
      unfold hp_hash_at in Hhash.
      replace (hayoff + position + m1 - 1) with (hayoff + position + (m1 - 1)) in Hhash by ring.
      replace (needleoff + m1 - 1) with (needleoff + (m1 - 1)) in Hhash by ring.
      rewrite (Hcmp (m1 - 1) ltac:(lia)) in Hhash.
      eapply hp_hash_last_byte_injective; [apply Hb|apply Hb|exact Hhash]. }
  unfold hp_search_from in PreH20 at 1. prog_nf in PreH20.
  unfold_loop in PreH20. prog_nf in PreH20.
  unfold hp_search_body in PreH20 at 1. prog_nf in PreH20.
  safe_choice_r PreH20. safe_choice_l PreH20.
  unfold break in PreH20. prog_nf in PreH20.
  unfold hp_ptr_result. destruct (Z.eq_dec hs 0); [exfalso; lia|].
  replace (hs - (base + hayoff)) with position by lia.
  exact PreH20.
Qed.

Lemma proof_of_horspool_memmem_refinement_return_wit_3 : horspool_memmem_refinement_return_wit_3.
Proof.
  LLM_pre_process ltac:(lia).
  split_pure_spatial.
  - cancel.
  - assert (Et : tmp = m1) by lia.
    destruct (PreH40 Et) as [Bound Tail].
    assert (Addr : hs + (-base) * sizeof(UCHAR) = hayoff + position) by lia.
    rewrite Addr in PreH2.
    pose proof ((proj1 PreH2) PreH1) as Prefix.
    assert (Match : hp_match_at bytes hayoff hs_len needleoff ne_len position).
    { unfold hp_match_at. split; [lia | ]. split; [exact Bound | ].
      intros i Hi. destruct (Z_lt_ge_dec i m1) as [Less | Last].
      { apply Prefix; lia. }
      assert (Ei : i = m1) by lia. subst i.
      unfold hp_hash_at in Tail.
      assert (Prev : Znth (hayoff + position + m1 - 1) bytes 0 =
                     Znth (needleoff + m1 - 1) bytes 0).
      { replace (hayoff + position + m1 - 1) with (hayoff + position + (m1 - 1)) by lia.
        replace (needleoff + m1 - 1) with (needleoff + (m1 - 1)) by lia.
        apply Prefix; lia. }
      rewrite Prev in Tail.
      eapply hp_hash_last_byte_injective; [ | | exact Tail];
        assert (Bytes : Forall (fun v : Z => 0 <= v <= 255) bytes)
          by (unfold hp_inputs in PreH23; tauto);
        unfold Znth;
        match goal with |- 0 <= nth ?i ?l 0 < 256 =>
          destruct (lt_dec i (List.length l)) as [InRange | OutRange];
          [ pose proof (proj1 (@Forall_nth Z (fun v => 0 <= v <= 255) bytes) Bytes _ 0 InRange) as B;
            cbv beta in B; lia
          | rewrite nth_overflow by lia; lia ]
        end. }
    unfold hp_search_from in PreH24 at 1. prog_nf in PreH24.
    unfold_loop in PreH24. prog_nf in PreH24.
    unfold hp_search_body in PreH24 at 1. prog_nf in PreH24.
    safe_choice_r PreH24. safe_choice_l PreH24.
    unfold break in PreH24 at 1. prog_nf in PreH24.
    dump_pre_spatial. unfold hp_ptr_result.
    destruct (Z.eq_dec hs 0); [lia | ].
    replace (hs - (base + hayoff)) with position by lia.
    exact PreH24.
Qed.

Lemma proof_of_horspool_memmem_refinement_return_wit_4 : horspool_memmem_refinement_return_wit_4.
Proof.
  LLM_pre_process ltac:(lia).
split_pure_spatial.
- cancel.
- dump_pre_spatial.
  unfold hp_search_from in PreH15 at 1. prog_nf in PreH15.
  unfold_loop in PreH15. prog_nf in PreH15.
  unfold hp_search_body in PreH15 at 1. prog_nf in PreH15.
  safe_choice_l PreH15.
  + unfold break in PreH15. prog_nf in PreH15. exact PreH15.
Qed.

Lemma proof_of_horspool_memmem_refinement_partial_solve_wit_2_pure : horspool_memmem_refinement_partial_solve_wit_2_pure.
Proof.
  LLM_pre_process ltac:(lia).
Qed.

Lemma proof_of_horspool_memmem_refinement_partial_solve_wit_4_pure : horspool_memmem_refinement_partial_solve_wit_4_pure.
Proof.
  LLM_pre_process ltac:(lia).
Qed.

Lemma proof_of_horspool_memmem_refinement_partial_solve_wit_6_pure : horspool_memmem_refinement_partial_solve_wit_6_pure.
Proof.
  LLM_pre_process ltac:(lia).
Qed.

Lemma proof_of_horspool_memmem_refinement_partial_solve_wit_8_pure : horspool_memmem_refinement_partial_solve_wit_8_pure.
Proof.
unfold horspool_memmem_refinement_partial_solve_wit_8_pure; left; intros.
  repeat rewrite sizeof_uchar in *.
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_horspool_memmem_refinement_partial_solve_wit_10_pure : horspool_memmem_refinement_partial_solve_wit_10_pure.
Proof.
  LLM_pre_process ltac:(lia).
  match goal with H : tmp = m1 -> _ /\ _ |- _ =>
    destruct (H ltac:(lia)) as [Hwindow Hhash]
  end.
  match goal with H : hp_filter_offset m1 offset |- _ =>
    specialize (H ltac:(lia))
  end.
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_horspool_memmem_refinement_partial_solve_wit_11_pure : horspool_memmem_refinement_partial_solve_wit_11_pure.
Proof.
unfold horspool_memmem_refinement_partial_solve_wit_11_pure; left; intros.
  repeat rewrite sizeof_uchar in *.
  match goal with H : tmp = m1 -> _ /\ _ |- _ =>
    specialize (H ltac:(lia)); destruct H as [Hwindow Hhash]
  end.
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_horspool_memmem_refinement_partial_solve_wit_12_pure : horspool_memmem_refinement_partial_solve_wit_12_pure.
Proof.
unfold horspool_memmem_refinement_partial_solve_wit_12_pure; left; intros.
  repeat rewrite sizeof_uchar in *.
  match goal with H : tmp = m1 -> _ /\ _ |- _ =>
    specialize (H ltac:(lia)); destruct H as [Hwindow Hhash]
  end.
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_horspool_memmem_refinement_low_level_spec_entail_high_level_spec : horspool_memmem_refinement_low_level_spec_entail_high_level_spec.
Proof.
  LLM_pre_process ltac:(lia).
  Exists base length bytes hayoff needleoff.
  Exists (MonadErr.nrm (hp_search_from bytes hayoff hs_len needleoff ne_len 0) tt).
  split_pure_spatial.
  - cancel. Intros_r retval. apply_sepcon_adjoint.
    Intros_p Hexec.
    split_pure_spatial; [cancel | dump_pre_spatial].
    pose proof (Hoare_safeexec_compose _ _ _
      (hp_rel_g0_search_entry_correct bytes hayoff hs_len needleoff ne_len)
      _ _ _ Hexec I) as [st [Hpost _]].
    unfold hp_ptr_result in Hpost. destruct (Z.eq_dec retval 0) as [Hz|Hz].
    + left; split; assumption.
    + right; exists (retval - (base + hayoff)). split; [lia | exact Hpost].
  - split_pures; dump_pre_spatial; auto.
    apply safeExec_monad_Atrue_finnal.
    exact (proj2 (hp_rel_g0_search_entry_correct bytes hayoff hs_len needleoff ne_len) tt I).
Qed.

(* Provided by the generated auto proof.
Lemma proof_of_horspool_memmem_refinement_entail_wit_10_2 : horspool_memmem_refinement_entail_wit_10_2.
Proof.
LLM_pre_process ltac:(lia || int_auto).
  Exists table position.
  split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto; try lia; try ring].
Qed.
*)
