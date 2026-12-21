(* Dynamic-frontier refinement for glibc strstr's modified Horspool path.
   The algorithmic proof bodies are migrated from the fixed-length proof.
   Explicit local H facts retain that proof's hypotheses, now at the complete
   logical haylen; the separate known witness tracks runtime discovery. *)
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
From SimpleC.EE.stdlib.glibc Require Import horspool_dynamic_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.stdlib.glibc.horspool_memmem_rel_lib.
Local Open Scope monad.
Local Open Scope sac.

Require SimpleC.EE.stdlib.glibc.horspool_memmem_rel_proof_manual.
Require Import SimpleC.EE.stdlib.glibc.horspool_dynamic_lib.

Ltac hp_addresses := repeat rewrite sizeof_uchar in *; repeat rewrite Z.mul_1_r in *.


Lemma proof_of_hp_hash2_entail_wit_1 : hp_hash2_entail_wit_1.
Proof.
exact horspool_memmem_rel_proof_manual.proof_of_hp_hash2_entail_wit_1.
Qed.

Lemma proof_of_hp_hash2_return_wit_1 : hp_hash2_return_wit_1.
Proof.
exact horspool_memmem_rel_proof_manual.proof_of_hp_hash2_return_wit_1.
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
  destruct PreH30 as [Hlen Htab]. split.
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
  pose proof (proj2 PreH33 retval (conj PreH5 PreH6)) as [Hb _].
  assert (Hv : unsigned_last_nbits (Znth retval table 0) 64 = Znth retval table 0)
    by (unfold unsigned_last_nbits; apply Z.mod_small; cbn; lia).
  rewrite Hv.
  assert (Hs : unsigned_last_nbits (m1 - Znth retval table 0) 64 =
               m1 - Znth retval table 0)
    by (unfold unsigned_last_nbits; apply Z.mod_small; cbn; lia).
  rewrite Hs.
  Exists (replace_Znth retval_2 m1 table) 0 hs_len.
  split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto; try lia].
  - unfold hp_table_final. exists table.
    replace (needleoff + ne_len - 1) with (needleoff + m1) by lia.
    rewrite <- PreH25. split; [exact PreH33 | split; congruence].
  - unfold hp_filter_offset. intros; lia.
  - unfold hp_no_match_before. intros; lia.
Qed.

Lemma proof_of_horspool_memmem_refinement_entail_wit_5_1 : horspool_memmem_refinement_entail_wit_5_1.
Proof.
  LLM_pre_process ltac:(lia).
repeat rewrite Z.mul_1_r in *.
assert (E : search_end + (m1 + 1 + -haystack) = known) by lia.
rewrite E in PreH2.
pose proof (hp_probe_bounds haylen known 2048 retval ltac:(lia) ltac:(lia) PreH2) as (B & F & T).
Exists table position (known + retval). split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto; try lia; try ring].
Qed.

Lemma proof_of_horspool_memmem_refinement_entail_wit_5_2 : horspool_memmem_refinement_entail_wit_5_2.
Proof.
  LLM_pre_process ltac:(lia).
repeat rewrite Z.mul_1_r in *. Exists table position known. split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto; try lia; try ring].
Qed.

Lemma proof_of_horspool_memmem_refinement_entail_wit_6 : horspool_memmem_refinement_entail_wit_6.
Proof.
  LLM_pre_process ltac:(lia).
  Exists table (position + m1) known.
  replace (position + m1 - m1) with position by lia.
  split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto; try lia; try ring].
Qed.

Lemma proof_of_horspool_memmem_refinement_entail_wit_7 : horspool_memmem_refinement_entail_wit_7.
Proof.
  LLM_pre_process ltac:(lia).
  Exists table (position + m1) known.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
    + unfold hp_search_from in PreH19 at 1; prog_nf in PreH19.
      unfold_loop in PreH19; prog_nf in PreH19.
      unfold hp_search_body in PreH19 at 1; prog_nf in PreH19.
      safe_choice_r PreH19. safe_choice_r PreH19; [|lia].
      prog_nf in PreH19.
      apply safeExec_any_bind with (a := position + m1 - m1) in PreH19.
      prog_nf in PreH19. safe_step PreH19.
      * unfold continue in PreH19 at 1; prog_nf in PreH19. exact PreH19.
      * unfold hp_valid_skip. split; [lia|]. intros c Hc.
        eapply (hp_endpoint_skip bytes hayoff haylen needleoff ne_len table shift1 position tmp); eauto; try lia.
        rewrite <- PreH21; exact PreH35.
    + replace (position + m1 - m1) with (position - tmp) by lia.
      eapply hp_endpoint_skip; eauto; try lia.
      rewrite <- PreH21; exact PreH35.
Qed.

Lemma proof_of_horspool_memmem_refinement_entail_wit_8 : horspool_memmem_refinement_entail_wit_8.
Proof.
  LLM_pre_process ltac:(lia).
  Exists table position known. split_pure_spatial; [cancel|].
  split_pures; dump_pre_spatial; auto; try lia.
  all: try solve [rewrite PreH1; f_equal; f_equal; lia].
  all: destruct PreH26 as (internal & (Hlen & Hp) & Hshift & ->);
    specialize (Hp retval ltac:(lia)); destruct Hp as (Hb & _);
    destruct (Z.eq_dec (hp_hash_at bytes (needleoff + ne_len - 1)) retval) as [He|He].
  all: try solve [rewrite He, Znth_replace_Znth_Same by lia; lia].
  all: rewrite Znth_replace_Znth_Diff; try lia; try assumption;
    rewrite Hlen; unfold hp_hash_at, hp_hash; apply Z.mod_pos_bound; lia.
Qed.

Lemma proof_of_horspool_memmem_refinement_entail_wit_9_1 : horspool_memmem_refinement_entail_wit_9_1.
Proof.
  LLM_pre_process ltac:(lia).
  Exists table (position - tmp) known.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
    + destruct (Z.eq_dec tmp m1) as [->|Hne]; [exact PreH18|].
      unfold hp_search_from in PreH18 at 1; prog_nf in PreH18.
      unfold_loop in PreH18; prog_nf in PreH18.
      unfold hp_search_body in PreH18 at 1; prog_nf in PreH18.
      safe_choice_r PreH18. safe_choice_r PreH18; [|lia].
      prog_nf in PreH18.
      apply safeExec_any_bind with (a := position - tmp) in PreH18.
      prog_nf in PreH18. safe_step PreH18.
      * unfold continue in PreH18 at 1; prog_nf in PreH18. exact PreH18.
      * unfold hp_valid_skip. split; [lia|]. intros c Hc.
        eapply (hp_endpoint_skip bytes hayoff haylen needleoff ne_len table shift1 position tmp); eauto; try lia.
        rewrite <- PreH20; exact PreH34.
    + eapply hp_endpoint_skip; eauto; try lia.
      rewrite <- PreH20; exact PreH34.
    + intros E; split; [lia|].
      replace (hayoff + (position - tmp) + m1) with (hayoff + position) by lia.
      replace (needleoff + m1) with (needleoff + ne_len - 1) by lia.
      destruct PreH24 as (internal & (Hlen & Hp) & Hshift & Et).
      rewrite Et in PreH33.
      destruct (Z.eq_dec (hp_hash_at bytes (needleoff + ne_len - 1)) (hp_hash_at bytes (hayoff + position))) as [He|He]; [symmetry; exact He|].
      assert (Bh : 0 <= hp_hash_at bytes (hayoff + position) < 256) by (unfold hp_hash_at, hp_hash; apply Z.mod_pos_bound; lia).
      assert (Bn : 0 <= hp_hash_at bytes (needleoff + ne_len - 1) < 256) by (unfold hp_hash_at, hp_hash; apply Z.mod_pos_bound; lia).
      rewrite Znth_replace_Znth_Diff in PreH33 by (try rewrite Hlen; auto).
      specialize (Hp _ Bh). destruct Hp as (Hb & _). lia.
Qed.

Lemma proof_of_horspool_memmem_refinement_entail_wit_9_2 : horspool_memmem_refinement_entail_wit_9_2.
Proof.
  LLM_pre_process ltac:(lia).
  Exists table (position - tmp) known.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
    + unfold hp_search_from in PreH19 at 1; prog_nf in PreH19.
      unfold_loop in PreH19; prog_nf in PreH19.
      unfold hp_search_body in PreH19 at 1; prog_nf in PreH19.
      safe_choice_r PreH19. safe_choice_r PreH19; [|lia].
      prog_nf in PreH19.
      apply safeExec_any_bind with (a := position - tmp) in PreH19.
      prog_nf in PreH19. safe_step PreH19.
      * unfold continue in PreH19 at 1; prog_nf in PreH19. exact PreH19.
      * unfold hp_valid_skip. split; [lia|]. intros c Hc.
        eapply (hp_endpoint_skip bytes hayoff haylen needleoff ne_len table shift1 position tmp); eauto; try lia.
        rewrite <- PreH21; exact PreH35.
    + eapply hp_endpoint_skip; eauto; try lia.
      rewrite <- PreH21; exact PreH35.
Qed.

Lemma proof_of_horspool_memmem_refinement_entail_wit_10_1 : horspool_memmem_refinement_entail_wit_10_1.
Proof.
  LLM_pre_process ltac:(lia).
  Exists table position known. split_pure_spatial; [cancel|].
  specialize (PreH40 ltac:(lia)). destruct PreH40 as [Hguard Hhash].
  assert (Hmiss : ~ hp_match_at bytes hayoff haylen needleoff ne_len position).
  { eapply hp_memcmp_failure_excludes_match with (offset := 0) (count := m1) (result := retval); try lia; try exact PreH2.
    replace (hayoff + position + 0) with (hs + (-base) * sizeof(UCHAR)) by lia.
    replace (needleoff + 0) with needleoff by lia. exact PreH3. }
  assert (Hskip : hp_no_match_before bytes hayoff haylen needleoff ne_len (position + shift1)).
  { eapply hp_tail_aligned_mismatch_skip; eauto. rewrite <- PreH26.
    replace (needleoff + ne_len - 1) with (needleoff + m1) by lia. exact Hhash. }
  split_pures; dump_pre_spatial; auto; try lia.
  - unfold hp_search_from in PreH24 at 1; prog_nf in PreH24.
    unfold_loop in PreH24; prog_nf in PreH24.
    unfold hp_search_body in PreH24 at 1; prog_nf in PreH24.
    safe_choice_r PreH24; try lia. safe_choice_r PreH24; try lia. prog_nf in PreH24.
    apply safeExec_any_bind with (a := position + shift1) in PreH24.
    prog_nf in PreH24. safe_step PreH24.
    + unfold continue in PreH24 at 1; prog_nf in PreH24; exact PreH24.
    + unfold hp_valid_skip; split; [lia|]. intros c Hc; apply Hskip; lia.
  - unfold hp_filter_offset; lia.
Qed.

Lemma proof_of_horspool_memmem_refinement_entail_wit_10_2 : horspool_memmem_refinement_entail_wit_10_2.
Proof.
  LLM_pre_process ltac:(lia).
  Exists table position known. split_pure_spatial; [cancel|].
  specialize (PreH40 ltac:(lia)). destruct PreH40 as [Hguard Hhash].
  assert (Hmiss : ~ hp_match_at bytes hayoff haylen needleoff ne_len position).
  { eapply hp_memcmp_failure_excludes_match with (offset := 0) (count := m1) (result := retval); try lia; try exact PreH2.
    replace (hayoff + position + 0) with (hs + (-base) * sizeof(UCHAR)) by lia.
    replace (needleoff + 0) with needleoff by lia. exact PreH3. }
  assert (Hskip : hp_no_match_before bytes hayoff haylen needleoff ne_len (position + shift1)).
  { eapply hp_tail_aligned_mismatch_skip; eauto. rewrite <- PreH26.
    replace (needleoff + ne_len - 1) with (needleoff + m1) by lia. exact Hhash. }
  split_pures; dump_pre_spatial; auto; try lia.
  - unfold hp_search_from in PreH24 at 1; prog_nf in PreH24.
    unfold_loop in PreH24; prog_nf in PreH24.
    unfold hp_search_body in PreH24 at 1; prog_nf in PreH24.
    safe_choice_r PreH24; try lia. safe_choice_r PreH24; try lia. prog_nf in PreH24.
    apply safeExec_any_bind with (a := position + shift1) in PreH24.
    prog_nf in PreH24. safe_step PreH24.
    + unfold continue in PreH24 at 1; prog_nf in PreH24; exact PreH24.
    + unfold hp_valid_skip; split; [lia|]. intros c Hc; apply Hskip; lia.
  - unfold hp_filter_offset; lia.
Qed.

Lemma proof_of_horspool_memmem_refinement_entail_wit_10_3 : horspool_memmem_refinement_entail_wit_10_3.
Proof.
  LLM_pre_process ltac:(lia).
  Exists table position known. split_pure_spatial.
  - cancel.
  - assert (Et : tmp = m1) by lia.
    destruct (PreH44 Et) as [Bound Tail].
    assert (Mismatch : ~ hp_match_at bytes hayoff haylen needleoff ne_len position).
    { eapply hp_memcmp_failure_excludes_match with (offset := 0) (count := m1) (result := retval_2); try lia.
      replace (hayoff + position + 0) with (hs + (-base) * sizeof(UCHAR)) by lia.
      replace (needleoff + 0) with needleoff by lia.
      exact PreH3. }
    assert (Before : hp_no_match_before bytes hayoff haylen needleoff ne_len (position + shift1)).
    { eapply hp_tail_aligned_mismatch_skip; eauto.
      replace (needleoff + ne_len - 1) with (needleoff + m1) by lia.
      rewrite <- PreH30. exact Tail. }
    split_pures; try (dump_pre_spatial; assumption).
    + unfold hp_search_from in PreH28 at 1. prog_nf in PreH28.
      unfold_loop in PreH28. prog_nf in PreH28.
      unfold hp_search_body in PreH28 at 1. prog_nf in PreH28.
      safe_choice_r PreH28; try lia. safe_choice_r PreH28; try lia.
      prog_nf in PreH28.
      apply safeExec_any_bind with (a := position + shift1) in PreH28.
      prog_nf in PreH28. apply safeExec_test_bind in PreH28.
      2: { unfold hp_valid_skip. split; [lia | intros c HC; apply Before; lia]. }
      unfold continue in PreH28 at 1. prog_nf in PreH28.
      dump_pre_spatial. exact PreH28.
    + dump_pre_spatial. unfold hp_filter_offset in *.
      specialize (PreH37 ltac:(lia)). lia.
Qed.

Lemma proof_of_horspool_memmem_refinement_entail_wit_10_4 : horspool_memmem_refinement_entail_wit_10_4.
Proof.
  LLM_pre_process ltac:(lia).
  Exists table position known. split_pure_spatial.
  - cancel.
  - assert (Et : tmp = m1) by lia.
    destruct (PreH44 Et) as [Bound Tail].
    assert (Mismatch : ~ hp_match_at bytes hayoff haylen needleoff ne_len position).
    { eapply hp_memcmp_failure_excludes_match with (offset := 0) (count := m1) (result := retval_2); try lia.
      replace (hayoff + position + 0) with (hs + (-base) * sizeof(UCHAR)) by lia.
      replace (needleoff + 0) with needleoff by lia.
      exact PreH3. }
    assert (Before : hp_no_match_before bytes hayoff haylen needleoff ne_len (position + shift1)).
    { eapply hp_tail_aligned_mismatch_skip; eauto.
      replace (needleoff + ne_len - 1) with (needleoff + m1) by lia.
      rewrite <- PreH30. exact Tail. }
    split_pures; try (dump_pre_spatial; assumption).
    + unfold hp_search_from in PreH28 at 1. prog_nf in PreH28.
      unfold_loop in PreH28. prog_nf in PreH28.
      unfold hp_search_body in PreH28 at 1. prog_nf in PreH28.
      safe_choice_r PreH28; try lia. safe_choice_r PreH28; try lia.
      prog_nf in PreH28.
      apply safeExec_any_bind with (a := position + shift1) in PreH28.
      prog_nf in PreH28. apply safeExec_test_bind in PreH28.
      2: { unfold hp_valid_skip. split; [lia | intros c HC; apply Before; lia]. }
      unfold continue in PreH28 at 1. prog_nf in PreH28.
      dump_pre_spatial. exact PreH28.
    + dump_pre_spatial. unfold hp_filter_offset in *.
      specialize (PreH37 ltac:(lia)). lia.
Qed.

Lemma proof_of_horspool_memmem_refinement_entail_wit_10_5 : horspool_memmem_refinement_entail_wit_10_5.
Proof.
  LLM_pre_process ltac:(lia).
  Exists table position known. split_pure_spatial.
  - cancel.
  - assert (Et : tmp = m1) by lia.
    destruct (PreH39 Et) as [Bound Tail].
    assert (Mismatch : ~ hp_match_at bytes hayoff haylen needleoff ne_len position).
    { pose proof (PreH32 ltac:(lia)) as Off.
      eapply hp_memcmp_failure_excludes_match with (offset := offset) (count := 8) (result := retval); try lia.
      replace (hayoff + position + offset) with (hs + (-base + offset) * sizeof(UCHAR)) by lia.
      exact PreH2. }
    assert (Before : hp_no_match_before bytes hayoff haylen needleoff ne_len (position + shift1)).
    { eapply hp_tail_aligned_mismatch_skip; eauto.
      replace (needleoff + ne_len - 1) with (needleoff + m1) by lia.
      rewrite <- PreH25. exact Tail. }
    split_pures; try (dump_pre_spatial; assumption).
    + unfold hp_search_from in PreH23 at 1. prog_nf in PreH23.
      unfold_loop in PreH23. prog_nf in PreH23.
      unfold hp_search_body in PreH23 at 1. prog_nf in PreH23.
      safe_choice_r PreH23; try lia. safe_choice_r PreH23; try lia.
      prog_nf in PreH23.
      apply safeExec_any_bind with (a := position + shift1) in PreH23.
      prog_nf in PreH23. apply safeExec_test_bind in PreH23.
      2: { unfold hp_valid_skip. split; [lia | intros c HC; apply Before; lia]. }
      unfold continue in PreH23 at 1. prog_nf in PreH23.
      dump_pre_spatial. exact PreH23.
Qed.

Lemma proof_of_horspool_memmem_refinement_entail_wit_11_1 : horspool_memmem_refinement_entail_wit_11_1.
Proof.
  LLM_pre_process ltac:(lia).
  Exists table (position + shift1) known.
  split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto; try lia; try ring].
Qed.

(* Provided by proof_auto.
Lemma proof_of_horspool_memmem_refinement_entail_wit_11_2 : horspool_memmem_refinement_entail_wit_11_2.
Proof.
unfold horspool_memmem_refinement_entail_wit_11_2; left; intros.
hp_addresses. Exists table_2 position_2 known_2. hp_finish.
Qed.
*)

Lemma proof_of_horspool_memmem_refinement_return_wit_1 : horspool_memmem_refinement_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia).
split_pure_spatial.
- cancel.
- dump_pre_spatial.
  assert (Etmp : tmp = m1) by lia.
  destruct (PreH39 Etmp) as [Hfit Hhash].
  assert (Ehs : hs + (-base) * sizeof(UCHAR) = hayoff + position) by lia.
  unfold hp_memcmp_result in PreH2. pose proof ((proj1 PreH2) PreH1) as Hcmp.
  rewrite Ehs in Hcmp.
  assert (Hb : forall z, 0 <= Znth z bytes 0 < 256).
  { unfold hp_inputs in PreH22. destruct PreH22 as (_ & _ & _ & _ & _ & _ & _ & _ & Hall).
    intro z. unfold Znth. destruct (lt_dec (Z.to_nat z) (List.length bytes)).
    - pose proof (proj1 (Forall_nth _ _) Hall _ 0 l) as Hz. cbn beta in Hz. lia.
    - rewrite nth_overflow by lia. lia. }
  assert (Hmatch : hp_match_at bytes hayoff haylen needleoff ne_len position).
  { unfold hp_match_at. repeat split; try lia. intros i Hi.
    destruct (Z_lt_ge_dec i m1).
    - apply Hcmp; lia.
    - assert (Ei : i = m1) by lia. subst i.
      unfold hp_hash_at in Hhash.
      replace (hayoff + position + m1 - 1) with (hayoff + position + (m1 - 1)) in Hhash by ring.
      replace (needleoff + m1 - 1) with (needleoff + (m1 - 1)) in Hhash by ring.
      rewrite (Hcmp (m1 - 1) ltac:(lia)) in Hhash.
      eapply hp_hash_last_byte_injective; [apply Hb|apply Hb|exact Hhash]. }
  unfold hp_search_from in PreH23 at 1. prog_nf in PreH23.
  unfold_loop in PreH23. prog_nf in PreH23.
  unfold hp_search_body in PreH23 at 1. prog_nf in PreH23.
  safe_choice_r PreH23. safe_choice_l PreH23.
  unfold break in PreH23. prog_nf in PreH23.
  unfold hp_ptr_result. destruct (Z.eq_dec hs 0); [exfalso; lia|].
  replace (hs - (base + hayoff)) with position by lia.
  exact PreH23.
Qed.

Lemma proof_of_horspool_memmem_refinement_return_wit_2 : horspool_memmem_refinement_return_wit_2.
Proof.
  LLM_pre_process ltac:(lia).
  split_pure_spatial.
  - cancel.
  - assert (Et : tmp = m1) by lia.
    destruct (PreH43 Et) as [Bound Tail].
    assert (Addr : hs + (-base) * sizeof(UCHAR) = hayoff + position) by lia.
    rewrite Addr in PreH2.
    pose proof ((proj1 PreH2) PreH1) as Prefix.
    assert (Match : hp_match_at bytes hayoff haylen needleoff ne_len position).
    { unfold hp_match_at. split; [lia | ]. split; [lia | ].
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
          by (unfold hp_inputs in PreH26; tauto);
        unfold Znth;
        match goal with |- 0 <= nth ?i ?l 0 < 256 =>
          destruct (lt_dec i (List.length l)) as [InRange | OutRange];
          [ pose proof (proj1 (@Forall_nth Z (fun v => 0 <= v <= 255) bytes) Bytes _ 0 InRange) as B;
            cbv beta in B; lia
          | rewrite nth_overflow by lia; lia ]
        end. }
    unfold hp_search_from in PreH27 at 1. prog_nf in PreH27.
    unfold_loop in PreH27. prog_nf in PreH27.
    unfold hp_search_body in PreH27 at 1. prog_nf in PreH27.
    safe_choice_r PreH27; try lia. safe_choice_l PreH27.
    unfold break in PreH27 at 1. prog_nf in PreH27.
    dump_pre_spatial. unfold hp_ptr_result.
    destruct (Z.eq_dec hs 0); [lia | ].
    replace (hs - (base + hayoff)) with position by lia.
    exact PreH27.
Qed.

Lemma proof_of_horspool_memmem_refinement_return_wit_3 : horspool_memmem_refinement_return_wit_3.
Proof.
  LLM_pre_process ltac:(lia).
repeat rewrite Z.mul_1_r in *.
assert (E : search_end + (m1 + 1 + -haystack) = known) by lia.
rewrite E in PreH2.
pose proof (hp_probe_failure haylen known position ne_len retval
  ltac:(lia) ltac:(lia) ltac:(lia) PreH2 ltac:(lia)) as End.
split_pure_spatial; [cancel|]. dump_pre_spatial.
unfold hp_search_from in PreH20 at 1; prog_nf in PreH20.
unfold_loop in PreH20; prog_nf in PreH20.
unfold hp_search_body in PreH20 at 1; prog_nf in PreH20.
safe_choice_l PreH20.
- unfold break in PreH20 at 1; prog_nf in PreH20. exact PreH20.
- lia.
Qed.

Lemma proof_of_horspool_memmem_refinement_partial_solve_wit_2_pure : horspool_memmem_refinement_partial_solve_wit_2_pure.
Proof.
unfold horspool_memmem_refinement_partial_solve_wit_2_pure; try left; intros. hp_addresses.
try match goal with H : tmp = m1 -> _ /\ _ |- _ =>
  destruct (H ltac:(lia)) as [Hwindow Hhash] end.
try match goal with H : hp_filter_offset ?m ?o |- _ =>
  assert (filter_bounds : 0 <= o /\ o + 8 <= m) by (apply H; lia) end.
split_pures; dump_pre_spatial; try assumption; lia.
Qed.

Lemma proof_of_horspool_memmem_refinement_partial_solve_wit_4_pure : horspool_memmem_refinement_partial_solve_wit_4_pure.
Proof.
unfold horspool_memmem_refinement_partial_solve_wit_4_pure; try left; intros. hp_addresses.
try match goal with H : tmp = m1 -> _ /\ _ |- _ =>
  destruct (H ltac:(lia)) as [Hwindow Hhash] end.
try match goal with H : hp_filter_offset ?m ?o |- _ =>
  assert (filter_bounds : 0 <= o /\ o + 8 <= m) by (apply H; lia) end.
split_pures; dump_pre_spatial; try assumption; lia.
Qed.

Lemma proof_of_horspool_memmem_refinement_partial_solve_wit_6_pure : horspool_memmem_refinement_partial_solve_wit_6_pure.
Proof.
unfold horspool_memmem_refinement_partial_solve_wit_6_pure; try left; intros. hp_addresses.
try match goal with H : tmp = m1 -> _ /\ _ |- _ =>
  destruct (H ltac:(lia)) as [Hwindow Hhash] end.
try match goal with H : hp_filter_offset ?m ?o |- _ =>
  assert (filter_bounds : 0 <= o /\ o + 8 <= m) by (apply H; lia) end.
split_pures; dump_pre_spatial; try assumption; lia.
Qed.

Lemma proof_of_horspool_memmem_refinement_partial_solve_wit_8_pure : horspool_memmem_refinement_partial_solve_wit_8_pure.
Proof.
unfold horspool_memmem_refinement_partial_solve_wit_8_pure; try left; intros. hp_addresses.
try match goal with H : tmp = m1 -> _ /\ _ |- _ =>
  destruct (H ltac:(lia)) as [Hwindow Hhash] end.
try match goal with H : hp_filter_offset ?m ?o |- _ =>
  assert (filter_bounds : 0 <= o /\ o + 8 <= m) by (apply H; lia) end.
split_pures; dump_pre_spatial; try assumption; lia.
Qed.

Lemma proof_of_horspool_memmem_refinement_partial_solve_wit_9_pure : horspool_memmem_refinement_partial_solve_wit_9_pure.
Proof.
unfold horspool_memmem_refinement_partial_solve_wit_9_pure; try left; intros. hp_addresses.
try match goal with H : tmp = m1 -> _ /\ _ |- _ =>
  destruct (H ltac:(lia)) as [Hwindow Hhash] end.
try match goal with H : hp_filter_offset ?m ?o |- _ =>
  assert (filter_bounds : 0 <= o /\ o + 8 <= m) by (apply H; lia) end.
split_pures; dump_pre_spatial; try assumption; lia.
Qed.

Lemma proof_of_horspool_memmem_refinement_partial_solve_wit_11_pure : horspool_memmem_refinement_partial_solve_wit_11_pure.
Proof.
unfold horspool_memmem_refinement_partial_solve_wit_11_pure; try left; intros. hp_addresses.
try match goal with H : tmp = m1 -> _ /\ _ |- _ =>
  destruct (H ltac:(lia)) as [Hwindow Hhash] end.
try match goal with H : hp_filter_offset ?m ?o |- _ =>
  assert (filter_bounds : 0 <= o /\ o + 8 <= m) by (apply H; lia) end.
split_pures; dump_pre_spatial; try assumption; lia.
Qed.

Lemma proof_of_horspool_memmem_refinement_partial_solve_wit_12_pure : horspool_memmem_refinement_partial_solve_wit_12_pure.
Proof.
unfold horspool_memmem_refinement_partial_solve_wit_12_pure; try left; intros. hp_addresses.
try match goal with H : tmp = m1 -> _ /\ _ |- _ =>
  destruct (H ltac:(lia)) as [Hwindow Hhash] end.
try match goal with H : hp_filter_offset ?m ?o |- _ =>
  assert (filter_bounds : 0 <= o /\ o + 8 <= m) by (apply H; lia) end.
split_pures; dump_pre_spatial; try assumption; lia.
Qed.

Lemma proof_of_horspool_memmem_refinement_partial_solve_wit_13_pure : horspool_memmem_refinement_partial_solve_wit_13_pure.
Proof.
unfold horspool_memmem_refinement_partial_solve_wit_13_pure; try left; intros. hp_addresses.
try match goal with H : tmp = m1 -> _ /\ _ |- _ =>
  destruct (H ltac:(lia)) as [Hwindow Hhash] end.
try match goal with H : hp_filter_offset ?m ?o |- _ =>
  assert (filter_bounds : 0 <= o /\ o + 8 <= m) by (apply H; lia) end.
split_pures; dump_pre_spatial; try assumption; lia.
Qed.

Lemma proof_of_horspool_memmem_refinement_low_level_spec_entail_high_level_spec : horspool_memmem_refinement_low_level_spec_entail_high_level_spec.
Proof.
  LLM_pre_process ltac:(lia).
  Exists base length bytes hayoff needleoff haylen.
  Exists (MonadErr.nrm (hp_search_from bytes hayoff haylen needleoff ne_len 0) tt).
  split_pure_spatial.
  - cancel. Intros_r retval. apply_sepcon_adjoint.
    Intros_p Hexec.
    split_pure_spatial; [cancel | dump_pre_spatial].
    pose proof (Hoare_safeexec_compose _ _ _
      (hp_rel_g0_search_entry_correct bytes hayoff haylen needleoff ne_len)
      _ _ _ Hexec I) as [st [Hpost _]].
    unfold hp_ptr_result in Hpost. destruct (Z.eq_dec retval 0) as [Hz|Hz].
    + left; split; assumption.
    + right; exists (retval - (base + hayoff)). split; [lia | exact Hpost].
  - split_pures; dump_pre_spatial; auto.
    apply safeExec_monad_Atrue_finnal.
    exact (proj2 (hp_rel_g0_search_entry_correct bytes hayoff haylen needleoff ne_len) tt I).
Qed.

(* Provided by the generated auto proof.
Lemma proof_of_horspool_memmem_refinement_entail_wit_11_2 : horspool_memmem_refinement_entail_wit_11_2.
Proof.
LLM_pre_process ltac:(lia || int_auto).
hp_addresses. Exists table position known. hp_finish.
Qed.
*)
