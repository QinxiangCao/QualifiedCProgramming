From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Import P042_1551C_interesting_story_goal.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Import P042_1551C_interesting_story_c_program.
#[local] Existing Instance P042_1551C_interesting_story_c_program.ProgramCEnv | 0.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Import P042_1551C_interesting_story_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_lib.
Local Open Scope sac.

Lemma proof_of_solver_safety_wit_7_split_goal_1 : solver_safety_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | H : CountPrefixState (Znth ?idx ?words nil) ?scanned ?counts |- context [Znth ?digit ?counts 0] =>
      pose proof (letter_count_and_prefix_bounds__count_safety
        words idx scanned counts digit ltac:(lia) ltac:(lia) H) as Hbounds
  end.
  destruct Hbounds as [[Hnonneg Hcount] Hlength].
  dump_pre_spatial.
  int_auto.
Qed.

Lemma proof_of_solver_safety_wit_7_split_goal_2 : solver_safety_wit_7_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | H : CountPrefixState (Znth ?idx ?words nil) ?scanned ?counts |- context [Znth ?digit ?counts 0] =>
      pose proof (letter_count_and_prefix_bounds__count_safety
        words idx scanned counts digit ltac:(lia) ltac:(lia) H) as Hbounds
  end.
  destruct Hbounds as [[Hnonneg Hcount] Hlength].
  dump_pre_spatial.
  int_auto.
Qed.

Lemma proof_of_solver_safety_wit_7 : solver_safety_wit_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_7_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_7_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_15_split_goal_1 : solver_safety_wit_15_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | H : CountPrefixState (Znth ?idx ?words nil) ?scanned ?counts |- context [Znth ?digit ?counts 0] =>
      pose proof (letter_count_and_prefix_bounds__count_safety
        words idx scanned counts digit ltac:(lia) ltac:(lia) H) as Hbounds
  end.
  destruct Hbounds as [[Hnonneg Hcount] Hlength].
  dump_pre_spatial.
  int_auto.
Qed.

Lemma proof_of_solver_safety_wit_15_split_goal_2 : solver_safety_wit_15_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | H : CountPrefixState (Znth ?idx ?words nil) ?scanned ?counts |- context [Znth ?digit ?counts 0] =>
      pose proof (letter_count_and_prefix_bounds__count_safety
        words idx scanned counts digit ltac:(lia) ltac:(lia) H) as Hbounds
  end.
  destruct Hbounds as [[Hnonneg Hcount] Hlength].
  dump_pre_spatial.
  int_auto.
Qed.

Lemma proof_of_solver_safety_wit_15 : solver_safety_wit_15.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_15_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_15_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_16_split_goal_1 : solver_safety_wit_16_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | H : CountPrefixState (Znth ?idx ?words nil) ?scanned ?counts |- context [Znth ?digit ?counts 0] =>
      pose proof (letter_count_and_prefix_bounds__count_safety
        words idx scanned counts digit ltac:(lia) ltac:(lia) H) as Hbounds
  end.
  destruct Hbounds as [[Hnonneg Hcount] Hlength].
  dump_pre_spatial.
  int_auto.
Qed.

Lemma proof_of_solver_safety_wit_16_split_goal_2 : solver_safety_wit_16_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | H : CountPrefixState (Znth ?idx ?words nil) ?scanned ?counts |- context [Znth ?digit ?counts 0] =>
      pose proof (letter_count_and_prefix_bounds__count_safety
        words idx scanned counts digit ltac:(lia) ltac:(lia) H) as Hbounds
  end.
  destruct Hbounds as [[Hnonneg Hcount] Hlength].
  dump_pre_spatial.
  int_auto.
Qed.

Lemma proof_of_solver_safety_wit_16 : solver_safety_wit_16.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_16_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_16_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_28_split_goal_1 : solver_safety_wit_28_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  specialize (PreH15 (c * n + take) ltac:(nia)).
  int_auto.
Qed.

Lemma proof_of_solver_safety_wit_28_split_goal_2 : solver_safety_wit_28_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  specialize (PreH15 (c * n + take) ltac:(nia)).
  int_auto.
Qed.

Lemma proof_of_solver_safety_wit_28 : solver_safety_wit_28.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_28_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_28_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_32_split_goal_1 : solver_safety_wit_32_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  specialize (PreH16 (c * n + take) ltac:(nia)).
  int_auto.
Qed.

Lemma proof_of_solver_safety_wit_32_split_goal_2 : solver_safety_wit_32_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  specialize (PreH16 (c * n + take) ltac:(nia)).
  int_auto.
Qed.

Lemma proof_of_solver_safety_wit_32 : solver_safety_wit_32.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_32_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_32_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  set (score_mem := repeat (None : option Z) (Z.to_nat (5 * n))).
  assert (Hscore_len : Zlength score_mem = 5 * n).
  {
    unfold score_mem. rewrite Zlength_correct, repeat_length. lia.
  }
  assert (Hscore_state : ScoreBuildState words_data 0 score_mem).
  {
    unfold ScoreBuildState. split; [lia|].
    intros d k Hd Hk. split.
    - intros Hdone. lia.
    - intros _. unfold score_mem. rewrite Znth_repeat. reflexivity.
  }
  assert (Hchars : forall k q,
    (((0 <= k /\ k < n) /\ 0 <= q) /\
      q < Zlength (Znth k words_data nil)) ->
    97 <= Znth q (Znth k words_data nil) 0 <= 101).
  {
    intros k q [[[Hk0 Hklt] Hq0] Hqlt].
    assert (Hword : Znth k words_data inhabitant =
      Znth k words_data nil).
    { apply Znth_indep. lia. }
    apply PreH5. rewrite Hword.
    repeat split; try assumption; lia.
  }
  Exists score_mem.
  split_pure_spatial.
  - sep_apply_l_atomic
      (IntArray.undef_full_to_mixed_full retval (5 * n)).
    unfold score_mem. cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_solver_entail_wit_2_split_goal_spatial : solver_entail_wit_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hdefault : Znth i rows inhabitant = Znth i rows (@nil Z)).
  { unfold Znth. apply nth_indep.
    apply Nat2Z.inj_lt. rewrite Z2Nat.id by lia.
    rewrite <- Zlength_correct. lia. }
  rewrite Hdefault.
  destruct (PreH8 i ltac:(lia)) as [[Hrow Hvalid] Hlength].
  rewrite Hrow.
  unfold c_string, string_length.
  rewrite Zlength_app, Zlength_cons, Zlength_nil.
  cbn. cancel.
Qed.





Lemma proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_2_split_goal_spatial.
Qed.

Lemma proof_of_solver_entail_wit_3_split_goal_1 : solver_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply count_prefix_zero__char_prefix.
Qed.

Lemma proof_of_solver_entail_wit_3_split_goal_2 : solver_entail_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: reflexivity.
Qed.

Lemma proof_of_solver_entail_wit_3_split_goal_3 : solver_entail_wit_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite PreH1. apply string_length_nonneg.
Qed.

Lemma proof_of_solver_entail_wit_3_split_goal_4 : solver_entail_wit_3_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite c_string_Znth_inside by assumption.
  apply PreH6. unfold string_length in *. lia.
Qed.

Lemma proof_of_solver_entail_wit_3_split_goal_5 : solver_entail_wit_3_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: exact PreH1.
Qed.

Lemma proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_3_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_3_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_3_split_goal_3.
  - Goal_apply proof_of_solver_entail_wit_3_split_goal_4.
  - Goal_apply proof_of_solver_entail_wit_3_split_goal_5.
Qed.

Lemma proof_of_solver_entail_wit_4_split_goal_1 : solver_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  specialize (PreH20 j ltac:(lia)). lia.
Qed.

Lemma proof_of_solver_entail_wit_4_split_goal_2 : solver_entail_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  specialize (PreH20 j ltac:(lia)). lia.
Qed.

Lemma proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_4_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_4_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_5_split_goal_1 : solver_entail_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply count_prefix_step__char_prefix.
  - lia.
  - lia.
  - rewrite c_string_Znth_inside by (unfold string_length; lia). lia.
  - exact PreH24.
Qed.

Lemma proof_of_solver_entail_wit_5_split_goal_2 : solver_entail_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth. exact PreH22.
Qed.

Lemma proof_of_solver_entail_wit_5 : solver_entail_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_5_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_5_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_6_split_goal_1 : solver_entail_wit_6_split_goal_1.
Proof.
LLM_pre_process ltac:(lia || int_auto).
assert (j = len) by lia. subst j. assumption.
Qed.

Lemma proof_of_solver_entail_wit_6_split_goal_2 : solver_entail_wit_6_split_goal_2.
Proof.
LLM_pre_process ltac:(lia || int_auto).
unfold ScoreBuildState in PreH17. unfold ScoreRowState.
destruct PreH17 as [Hlen Hcells]. split; [exact Hlen|].
intros d k Hd Hk. specialize (Hcells d k Hd Hk).
destruct Hcells as [Hbefore Hafter].
split; [exact Hbefore|]. split.
- intros [_ Hbad]. lia.
- intro Hlater. apply Hafter. lia.
Qed.







Lemma proof_of_solver_entail_wit_6 : solver_entail_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_6_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_6_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_7_split_goal_1 : solver_entail_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
Qed.

Lemma proof_of_solver_entail_wit_7 : solver_entail_wit_7.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_entail_wit_7_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_8_split_goal_1 : solver_entail_wit_8_split_goal_1.
Proof.
LLM_pre_process ltac:(lia || int_auto).
subst n. apply score_row_store_step__score_row; try assumption; lia.
Qed.

Lemma proof_of_solver_entail_wit_8_split_goal_2 : solver_entail_wit_8_split_goal_2.
Proof.
LLM_pre_process ltac:(lia || int_auto).
rewrite Zlength_replace_Znth. assumption.
Qed.

Lemma proof_of_solver_entail_wit_8 : solver_entail_wit_8.
Proof.
aggressive_pre_process.
Goal_apply proof_of_solver_entail_wit_8_split_goal_1.
Goal_apply proof_of_solver_entail_wit_8_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_9_split_goal_1 : solver_entail_wit_9_split_goal_1.
Proof.
LLM_pre_process ltac:(lia || int_auto).
dump_pre_spatial. assert (c = 5) by lia. subst c.
apply score_row_complete__score_row; [lia|assumption].
Qed.

Lemma proof_of_solver_entail_wit_9_split_goal_spatial : solver_entail_wit_9_split_goal_spatial.
Proof.
LLM_pre_process ltac:(lia || int_auto).
pose proof (PreH8 i ltac:(lia)) as [[Hrow Hvalid] Hlimit].
assert (Hrowlen : Zlength (Znth i rows nil) = len + 1).
{ rewrite Hrow. unfold c_string. rewrite Zlength_app, Zlength_cons, Zlength_nil. lia. }
rewrite <- Hrow, <- Hrowlen.
pose proof (CharPtrArray2.missing_i_merge_to_full words i n row_ptr rows (Znth i rows nil) ltac:(lia)) as Hmerge.
rewrite replace_Znth_Znth in Hmerge by lia.
change CharPtrArray2.ElemArray.full with CharArray.full in Hmerge.
sep_apply_r_atomic Hmerge.
cancel (CharPtrArray2.missing_i words n i row_ptr rows).
cancel (CharArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil)).
replace (words + i * ptr_size_Z) with (words + i * 4)
  by (rewrite ptr_size_Z_eq_4; lia).
cancel.
Qed.







Lemma proof_of_solver_entail_wit_9 : solver_entail_wit_9.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_9_split_goal_spatial.
  - Goal_apply proof_of_solver_entail_wit_9_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_10 : solver_entail_wit_10.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : i = Zlength words_data) by lia.
  subst i.
  destruct (score_build_materialize__score_table words_data score_mem
    ltac:(lia) PreH12) as [scores [Hmem Htable]].
  pose proof (proj1 Htable) as Hscores_len.
  Exists scores.
  split_pure_spatial.
  - rewrite Hmem.
    sep_apply_l_atomic
      (IntArray.mixed_full_to_full score (5 * n) scores).
    cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_solver_entail_wit_11_split_goal_1 : solver_entail_wit_11_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  set (word_count := Zlength words_data) in *.
  set (d := p / word_count).
  set (k := p mod word_count).
  assert (Hn : 0 < word_count) by lia.
  assert (Hk : 0 <= k < word_count).
  { subst k. apply Z.mod_pos_bound. lia. }
  assert (Hd0 : 0 <= d).
  { subst d. apply Z_div_pos; lia. }
  assert (Hp : d * word_count + k = p).
  { subst d k. pose proof (Z.div_mod p word_count ltac:(lia)). nia. }
  assert (Hd5 : d < 5) by nia.
  assert (Hentry : Znth p scores 0 =
    WordScore (97 + d) (Znth k words_data nil)).
  {
    rewrite <- Hp.
    apply score_table_entry__score_table; try assumption; lia.
  }
  rewrite Hentry.
  pose proof (word_score_abs_bound__score_table
    (97 + d) (Znth k words_data nil)) as Hscore.
  pose proof (word_length_le_total__score_table words_data k
    ltac:(lia)) as Hword.
  lia.
Qed.

Lemma proof_of_solver_entail_wit_11_split_goal_2 : solver_entail_wit_11_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold AnswerState.
  repeat split; try lia.
Qed.

Lemma proof_of_solver_entail_wit_11_split_goal_3 : solver_entail_wit_11_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold PreparedScoreTable.
  destruct PreH7 as [Hlen Hblocks].
  split; [exact Hlen|].
  intros d Hd. split.
  - intros Hlt. lia.
  - intros _. apply Hblocks. exact Hd.
Qed.

Lemma proof_of_solver_entail_wit_11 : solver_entail_wit_11.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_11_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_11_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_11_split_goal_3.
Qed.

Lemma proof_of_solver_entail_wit_12 : solver_entail_wit_12.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  assert (Hcuts : 0 <= c * n <= (c + 1) * n /\
    (c + 1) * n <= 5 * n) by nia.
  assert (Hjoin : sublist 0 (c * n) scores ++
    sublist (c * n) ((c + 1) * n) scores ++
    sublist ((c + 1) * n) (5 * n) scores = scores).
  { rewrite <- (sublist_split (c * n) (5 * n)
      ((c + 1) * n) scores) by nia.
    rewrite <- (sublist_split 0 (5 * n) (c * n) scores) by nia.
    apply sublist_self. lia. }
  Exists (sublist 0 (c * n) scores)
    (sublist (c * n) ((c + 1) * n) scores)
    (sublist ((c + 1) * n) (5 * n) scores).
  split_pure_spatial.
  - sep_apply (IntArray.full_split_to_seg score ((c + 1) * n)
      (5 * n) scores ltac:(nia)).
    sep_apply (IntArray.seg_split_to_seg score 0 (c * n)
      ((c + 1) * n) (sublist 0 ((c + 1) * n) scores) ltac:(nia)).
    repeat rewrite Z.sub_0_r.
    repeat rewrite Zsublist_Zsublist0 by nia.
    sep_apply (IntArray.seg_to_full score (c * n) ((c + 1) * n)
      (sublist (c * n) ((c + 1) * n) scores)).
    replace ((c + 1) * n - c * n) with n by ring.
    cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + rewrite Hjoin. exact PreH12.
    + rewrite Zlength_sublist by nia. nia.
    + rewrite Zlength_sublist by nia. nia.
    + rewrite Zlength_sublist by nia. nia.
    + intros p Hp. rewrite Zlength_sublist in Hp by nia.
      rewrite Znth_sublist by nia. apply PreH14. nia.
Qed.

Lemma proof_of_solver_entail_wit_13 : solver_entail_wit_13.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  pose proof (prepared_table_replace_block__block_sorting words_data c n
    before block sorted after PreH4 ltac:(lia) PreH15 PreH16 PreH3 PreH17
    PreH13 PreH1 PreH2) as [Hprepared Hmiddle].
  assert (Hlength : Zlength (before ++ sorted ++ after) = 5 * n).
  { rewrite !Zlength_app. nia. }
  Exists (before ++ sorted ++ after).
  split_pure_spatial.
  - sep_apply (IntArray.full_to_seg (score + c * n * sizeof(INT))
      n sorted).
    pose proof (IntArray.seg_0_shift score (c * n) ((c + 1) * n) sorted) as Hshift.
    replace ((c + 1) * n - c * n) with n in Hshift by ring.
    rewrite <- Hshift.
    sep_apply (IntArray.seg_merge_to_seg score (c * n) ((c + 1) * n)
      (5 * n) sorted after ltac:(nia)).
    sep_apply (IntArray.seg_merge_to_seg score 0 (c * n)
      (5 * n) before (sorted ++ after) ltac:(nia)).
    sep_apply (IntArray.seg_to_full score 0 (5 * n) (before ++ sorted ++ after)).
    replace (score + 0 * sizeof(INT)) with score by ring.
    rewrite Z.sub_0_r. cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + rewrite Hmiddle. exact PreH2.
    + intros p Hp.
      eapply (prepared_table_pointwise_bounds__block_sorting words_data (c + 1)
        (before ++ sorted ++ after)); eauto; lia.
Qed.

Lemma proof_of_solver_entail_wit_14_split_goal_1 : solver_entail_wit_14_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  apply positive_prefix_zero__positive_prefix.
Qed.

Lemma proof_of_solver_entail_wit_14_split_goal_2 : solver_entail_wit_14_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  intros. nia.
Qed.





Lemma proof_of_solver_entail_wit_14 : solver_entail_wit_14.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_14_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_14_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_15_split_goal_1 : solver_entail_wit_15_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  set (block := sublist (c * n) ((c + 1) * n) scores) in *.
  assert (Hlen : Zlength block = n).
  { unfold block. rewrite Zlength_sublist by nia. nia. }
  assert (Hnth : Znth take block 0 = Znth (c * n + take) scores 0).
  { unfold block. rewrite Znth_sublist by nia. f_equal. lia. }
  rewrite <- Hnth in *.
  apply positive_prefix_step__positive_prefix; try assumption; lia.
Qed.

Lemma proof_of_solver_entail_wit_15_split_goal_2 : solver_entail_wit_15_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  set (block := sublist (c * n) ((c + 1) * n) scores) in *.
  assert (Hlen : Zlength block = n).
  { unfold block. rewrite Zlength_sublist by nia. nia. }
  assert (Hnth : Znth take block 0 = Znth (c * n + take) scores 0).
  { unfold block. rewrite Znth_sublist by nia. f_equal. lia. }
  assert (Hperm : Permutation (ScoreBlock words_data (97 + c)) block).
  { destruct PreH13 as [_ Hblocks].
    specialize (Hblocks c ltac:(lia)). cbn in Hblocks.
    destruct Hblocks as [Hprior _].
    specialize (Hprior ltac:(lia)). destruct Hprior as [Hp _].
    unfold block. rewrite PreH3. exact Hp. }
  pose proof (positive_word_scores_sum_bound__positive_prefix
    words_data (97 + c) block (take + 1) Hperm ltac:(lia)) as Hbound.
  rewrite sum_sublist_snoc__positive_prefix in Hbound by lia.
  destruct PreH23 as [_ [Hsum _]]. rewrite <- Hsum, Hnth in Hbound.
  lia.
Qed.

Lemma proof_of_solver_entail_wit_15_split_goal_3 : solver_entail_wit_15_split_goal_3.
Proof.
  LLM_pre_process ltac:(idtac).
  intros. nia.
Qed.

Lemma proof_of_solver_entail_wit_15 : solver_entail_wit_15.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_15_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_15_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_15_split_goal_3.
Qed.

Lemma proof_of_solver_entail_wit_16_1_split_goal_1 : solver_entail_wit_16_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hlen : Zlength (sublist (c * n) ((c + 1) * n) scores) = n).
  { rewrite Zlength_sublist by nia. nia. }
  destruct PreH12 as [_ Hblocks].
  specialize (Hblocks c ltac:(lia)).
  destruct Hblocks as [Hsorted _].
  specialize (Hsorted ltac:(lia)).
  rewrite <- PreH2 in Hsorted.
  eapply decreasing_positive_prefix_is_letter_best__letter_optimality
    with (block := sublist (c * n) ((c + 1) * n) scores)
         (acc := sum).
  - exact (proj1 Hsorted).
  - exact PreH14.
  - exact PreH22.
  - left. rewrite Hlen. lia.
Qed.

Lemma proof_of_solver_entail_wit_16_1 : solver_entail_wit_16_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_entail_wit_16_1_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_16_2_split_goal_1 : solver_entail_wit_16_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hlen : Zlength (sublist (c * n) ((c + 1) * n) scores) = n).
  { rewrite Zlength_sublist by nia. nia. }
  destruct PreH13 as [_ Hblocks].
  specialize (Hblocks c ltac:(lia)).
  destruct Hblocks as [Hsorted _].
  specialize (Hsorted ltac:(lia)).
  rewrite <- PreH3 in Hsorted.
  eapply decreasing_positive_prefix_is_letter_best__letter_optimality
    with (block := sublist (c * n) ((c + 1) * n) scores)
         (acc := sum).
  - exact (proj1 Hsorted).
  - exact PreH15.
  - exact PreH23.
  - right. split.
    + rewrite Hlen. exact PreH2.
    + rewrite Znth_sublist by nia.
      replace (take + c * n) with (c * n + take) by lia.
      exact PreH1.
Qed.

Lemma proof_of_solver_entail_wit_16_2 : solver_entail_wit_16_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_entail_wit_16_2_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_17_1_split_goal_1 : solver_entail_wit_17_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply prepared_score_entry_bounds__answer_transition; eauto; lia.
Qed.

Lemma proof_of_solver_entail_wit_17_1_split_goal_2 : solver_entail_wit_17_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (answer_state_step__answer_transition words_data c answer take ltac:(lia) ltac:(lia) PreH17 PreH19) as Hstep.
  rewrite Z.max_r in Hstep by lia.
  exact Hstep.
Qed.

Lemma proof_of_solver_entail_wit_17_1 : solver_entail_wit_17_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_17_1_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_17_1_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_17_2_split_goal_1 : solver_entail_wit_17_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply prepared_score_entry_bounds__answer_transition; eauto; lia.
Qed.

Lemma proof_of_solver_entail_wit_17_2_split_goal_2 : solver_entail_wit_17_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (answer_state_step__answer_transition words_data c answer take ltac:(lia) ltac:(lia) PreH17 PreH19) as Hstep.
  rewrite Z.max_l in Hstep by lia.
  exact Hstep.
Qed.

Lemma proof_of_solver_entail_wit_17_2 : solver_entail_wit_17_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_17_2_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_17_2_split_goal_2.
Qed.

Lemma proof_of_solver_return_wit_1_split_goal_1 : solver_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (c = 5) by lia.
  subst c.
  eapply answer_state_five_implies_spec__final_result; eauto.
Qed.

Lemma proof_of_solver_return_wit_1 : solver_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_solver_partial_solve_wit_2_pure_split_goal_1 : solver_partial_solve_wit_2_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial. destruct (PreH11 i ltac:(lia)) as [[_ Hvalid] _].
  exact Hvalid.
Qed.

Lemma proof_of_solver_partial_solve_wit_2_pure_split_goal_2 : solver_partial_solve_wit_2_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial. destruct (PreH11 i ltac:(lia)) as [_ Hlength].
  exact Hlength.
Qed.

Lemma proof_of_solver_partial_solve_wit_2_pure : solver_partial_solve_wit_2_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_2_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_2_pure_split_goal_2.
Qed.

