From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Import P036_1705C_mark_and_his_unfinished_essay_goal.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Import P036_1705C_mark_and_his_unfinished_essay_c_program.
#[local] Existing Instance P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv | 0.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Import P036_1705C_mark_and_his_unfinished_essay_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_lib.
Local Open Scope sac.

Lemma proof_of_solver_safety_wit_2_split_goal_1 : solver_safety_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH10 as [Hstates_len [Hinitial Hstep]].
  specialize (Hstep i ltac:(lia)).
  specialize (PreH15 i ltac:(lia)).
  rewrite (Znth_default__copy_safety _ ops i inhabitant (0, 0) ltac:(lia)) in PreH15.
  rewrite (Znth_default__copy_safety _ states i inhabitant nil ltac:(lia)) in PreH18.
  destruct Hstep as [[Hleft Hright] [Hbound Hnext]].
  destruct PreH15 as [Hl Hr].
  dump_pre_spatial.

  change (length <= 219902325555200000) in PreH20.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_2_split_goal_2 : solver_safety_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH10 as [Hstates_len [Hinitial Hstep]].
  specialize (Hstep i ltac:(lia)).
  specialize (PreH15 i ltac:(lia)).
  rewrite (Znth_default__copy_safety _ ops i inhabitant (0, 0) ltac:(lia)) in PreH15.
  rewrite (Znth_default__copy_safety _ states i inhabitant nil ltac:(lia)) in PreH18.
  destruct Hstep as [[Hleft Hright] [Hbound Hnext]].
  destruct PreH15 as [Hl Hr].
  dump_pre_spatial.

  change (length <= 219902325555200000) in PreH20.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_2 : solver_safety_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_2_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_2_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_3_split_goal_1 : solver_safety_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH10 as [Hstates_len [Hinitial Hstep]].
  specialize (Hstep i ltac:(lia)).
  specialize (PreH15 i ltac:(lia)).
  rewrite (Znth_default__copy_safety _ ops i inhabitant (0, 0) ltac:(lia)) in PreH15.
  rewrite (Znth_default__copy_safety _ states i inhabitant nil ltac:(lia)) in PreH18.
  destruct Hstep as [[Hleft Hright] [Hbound Hnext]].
  destruct PreH15 as [Hl Hr].
  dump_pre_spatial.

  change (length <= 219902325555200000) in PreH20.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_3_split_goal_2 : solver_safety_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH10 as [Hstates_len [Hinitial Hstep]].
  specialize (Hstep i ltac:(lia)).
  specialize (PreH15 i ltac:(lia)).
  rewrite (Znth_default__copy_safety _ ops i inhabitant (0, 0) ltac:(lia)) in PreH15.
  rewrite (Znth_default__copy_safety _ states i inhabitant nil ltac:(lia)) in PreH18.
  destruct Hstep as [[Hleft Hright] [Hbound Hnext]].
  destruct PreH15 as [Hl Hr].
  dump_pre_spatial.

  change (length <= 219902325555200000) in PreH20.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_3 : solver_safety_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_3_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_3_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_4_split_goal_1 : solver_safety_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH10 as [Hstates_len [Hinitial Hstep]].
  specialize (Hstep i ltac:(lia)).
  specialize (PreH15 i ltac:(lia)).
  rewrite (Znth_default__copy_safety _ ops i inhabitant (0, 0) ltac:(lia)) in PreH15.
  rewrite (Znth_default__copy_safety _ states i inhabitant nil ltac:(lia)) in PreH18.
  destruct Hstep as [[Hleft Hright] [Hbound Hnext]].
  destruct PreH15 as [Hl Hr].
  dump_pre_spatial.

  change (length <= 219902325555200000) in PreH20.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_4_split_goal_2 : solver_safety_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH10 as [Hstates_len [Hinitial Hstep]].
  specialize (Hstep i ltac:(lia)).
  specialize (PreH15 i ltac:(lia)).
  rewrite (Znth_default__copy_safety _ ops i inhabitant (0, 0) ltac:(lia)) in PreH15.
  rewrite (Znth_default__copy_safety _ states i inhabitant nil ltac:(lia)) in PreH18.
  destruct Hstep as [[Hleft Hright] [Hbound Hnext]].
  destruct PreH15 as [Hl Hr].
  dump_pre_spatial.

  change (length <= 219902325555200000) in PreH20.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_4 : solver_safety_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_4_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_4_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_12_split_goal_1 : solver_safety_wit_12_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hi : 0 <= i < Zlength ops) by lia.
  pose proof (copy_paste_states_length_pow_bound__copy_state_transition
    text ops states i PreH11 PreH4 ltac:(lia)) as Hbound.
  assert (Hpow : 2 ^ i <= 2 ^ 40) by (apply Z.pow_le_mono_r; lia).
  pose proof PreH11 as [Hstates_len [Hinitial Hstep]].
  specialize (Hstep i Hi).
  destruct Hstep as [[Hleft Hright] [Hright_bound Hnext]].
  specialize (PreH16 i ltac:(lia)).
  rewrite (Znth_default__copy_safety _ ops i inhabitant (0,0) Hi) in PreH16.
  destruct PreH16 as [Hleft_eq Hright_eq].
  unfold StateLengthsPrefix in PreH17.
  destruct PreH17 as [Hbefore_len Hbefore].
  specialize (Hbefore i ltac:(lia)).
  pose proof (Zlength_nonneg (Znth i states nil)) as Hnonneg.
  change (2 ^ i <= 1099511627776) in Hpow.
  change (k <= 219902325555200000) in PreH26.
  replace (i - 0) with i in * by lia.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_12_split_goal_2 : solver_safety_wit_12_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hi : 0 <= i < Zlength ops) by lia.
  pose proof (copy_paste_states_length_pow_bound__copy_state_transition
    text ops states i PreH11 PreH4 ltac:(lia)) as Hbound.
  assert (Hpow : 2 ^ i <= 2 ^ 40) by (apply Z.pow_le_mono_r; lia).
  pose proof PreH11 as [Hstates_len [Hinitial Hstep]].
  specialize (Hstep i Hi).
  destruct Hstep as [[Hleft Hright] [Hright_bound Hnext]].
  specialize (PreH16 i ltac:(lia)).
  rewrite (Znth_default__copy_safety _ ops i inhabitant (0,0) Hi) in PreH16.
  destruct PreH16 as [Hleft_eq Hright_eq].
  unfold StateLengthsPrefix in PreH17.
  destruct PreH17 as [Hbefore_len Hbefore].
  specialize (Hbefore i ltac:(lia)).
  pose proof (Zlength_nonneg (Znth i states nil)) as Hnonneg.
  change (2 ^ i <= 1099511627776) in Hpow.
  change (k <= 219902325555200000) in PreH26.
  replace (i - 0) with i in * by lia.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_12 : solver_safety_wit_12.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_12_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_12_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_13_split_goal_1 : solver_safety_wit_13_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hi : 0 <= i < Zlength ops) by lia.
  pose proof (copy_paste_states_length_pow_bound__copy_state_transition
    text ops states i PreH11 PreH4 ltac:(lia)) as Hbound.
  assert (Hpow : 2 ^ i <= 2 ^ 40) by (apply Z.pow_le_mono_r; lia).
  pose proof PreH11 as [Hstates_len [Hinitial Hstep]].
  specialize (Hstep i Hi).
  destruct Hstep as [[Hleft Hright] [Hright_bound Hnext]].
  specialize (PreH16 i ltac:(lia)).
  rewrite (Znth_default__copy_safety _ ops i inhabitant (0,0) Hi) in PreH16.
  destruct PreH16 as [Hleft_eq Hright_eq].
  unfold StateLengthsPrefix in PreH17.
  destruct PreH17 as [Hbefore_len Hbefore].
  specialize (Hbefore i ltac:(lia)).
  pose proof (Zlength_nonneg (Znth i states nil)) as Hnonneg.
  change (2 ^ i <= 1099511627776) in Hpow.
  change (k <= 219902325555200000) in PreH26.
  replace (i - 0) with i in * by lia.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_13_split_goal_2 : solver_safety_wit_13_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hi : 0 <= i < Zlength ops) by lia.
  pose proof (copy_paste_states_length_pow_bound__copy_state_transition
    text ops states i PreH11 PreH4 ltac:(lia)) as Hbound.
  assert (Hpow : 2 ^ i <= 2 ^ 40) by (apply Z.pow_le_mono_r; lia).
  pose proof PreH11 as [Hstates_len [Hinitial Hstep]].
  specialize (Hstep i Hi).
  destruct Hstep as [[Hleft Hright] [Hright_bound Hnext]].
  specialize (PreH16 i ltac:(lia)).
  rewrite (Znth_default__copy_safety _ ops i inhabitant (0,0) Hi) in PreH16.
  destruct PreH16 as [Hleft_eq Hright_eq].
  unfold StateLengthsPrefix in PreH17.
  destruct PreH17 as [Hbefore_len Hbefore].
  specialize (Hbefore i ltac:(lia)).
  pose proof (Zlength_nonneg (Znth i states nil)) as Hnonneg.
  change (2 ^ i <= 1099511627776) in Hpow.
  change (k <= 219902325555200000) in PreH26.
  replace (i - 0) with i in * by lia.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_13 : solver_safety_wit_13.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_13_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_13_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_14_split_goal_1 : solver_safety_wit_14_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hi : 0 <= i < Zlength ops) by lia.
  pose proof (copy_paste_states_length_pow_bound__copy_state_transition
    text ops states i PreH11 PreH4 ltac:(lia)) as Hbound.
  assert (Hpow : 2 ^ i <= 2 ^ 40) by (apply Z.pow_le_mono_r; lia).
  pose proof PreH11 as [Hstates_len [Hinitial Hstep]].
  specialize (Hstep i Hi).
  destruct Hstep as [[Hleft Hright] [Hright_bound Hnext]].
  specialize (PreH16 i ltac:(lia)).
  rewrite (Znth_default__copy_safety _ ops i inhabitant (0,0) Hi) in PreH16.
  destruct PreH16 as [Hleft_eq Hright_eq].
  unfold StateLengthsPrefix in PreH17.
  destruct PreH17 as [Hbefore_len Hbefore].
  specialize (Hbefore i ltac:(lia)).
  pose proof (Zlength_nonneg (Znth i states nil)) as Hnonneg.
  change (2 ^ i <= 1099511627776) in Hpow.
  change (k <= 219902325555200000) in PreH26.
  replace (i - 0) with i in * by lia.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_14_split_goal_2 : solver_safety_wit_14_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hi : 0 <= i < Zlength ops) by lia.
  pose proof (copy_paste_states_length_pow_bound__copy_state_transition
    text ops states i PreH11 PreH4 ltac:(lia)) as Hbound.
  assert (Hpow : 2 ^ i <= 2 ^ 40) by (apply Z.pow_le_mono_r; lia).
  pose proof PreH11 as [Hstates_len [Hinitial Hstep]].
  specialize (Hstep i Hi).
  destruct Hstep as [[Hleft Hright] [Hright_bound Hnext]].
  specialize (PreH16 i ltac:(lia)).
  rewrite (Znth_default__copy_safety _ ops i inhabitant (0,0) Hi) in PreH16.
  destruct PreH16 as [Hleft_eq Hright_eq].
  unfold StateLengthsPrefix in PreH17.
  destruct PreH17 as [Hbefore_len Hbefore].
  specialize (Hbefore i ltac:(lia)).
  pose proof (Zlength_nonneg (Znth i states nil)) as Hnonneg.
  change (2 ^ i <= 1099511627776) in Hpow.
  change (k <= 219902325555200000) in PreH26.
  replace (i - 0) with i in * by lia.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_14 : solver_safety_wit_14.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_14_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_14_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Proof.
LLM_pre_process ltac:(lia || int_auto).
  pose proof PreH9 as [_ [_ [_ [_ [states [HL [HS [HT HQ]]]]]]]].
  assert (HC : CopyPasteStates text ops states) by (exact (conj HL (conj HS HT))).
  assert (HZ : Znth 0 states inhabitant = text).
  { rewrite (Znth_default__copy_safety _ states 0 inhabitant nil) by lia. exact HS. }
  Exists states (@nil Z).
  split_pure_spatial.
  - sep_apply_l_atomic (Int64Array.undef_full_to_undef_seg (&("before")) 40).
    rewrite Int64Array.seg_empty.
    cancel. split_pure_spatial; [cancel | dump_pre_spatial; reflexivity].
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + rewrite HZ. unfold string_length in PreH1. exact PreH1.
    + unfold string_length in PreH1. lia.
    + unfold string_length in PreH1. change (retval <= 219902325555200000). lia.
    + split; [reflexivity | intros j Hj; lia].
Qed.

Lemma proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Proof.
LLM_pre_process ltac:(lia || int_auto).
  pose proof PreH10 as [HL [HS HT]].
  assert (HI : 0 <= i < Zlength ops) by lia.
  specialize (HT i HI).
  destruct HT as [HLR [HR HN]].
  pose proof (PreH15 i ltac:(lia)) as [HOPl HOPr].
  rewrite (Znth_default__copy_safety _ ops i inhabitant (0,0) HI) in HOPl, HOPr.
  rewrite (Znth_default__copy_safety _ states i inhabitant nil ltac:(lia)) in PreH18.
  assert (HNlen : length + (Znth i rights 0 - Znth i lefts 0 + 1) =
      Zlength (Znth (i+1) states inhabitant)).
  { rewrite (Znth_default__copy_safety _ states (i+1) inhabitant nil) by lia.
    rewrite HN. unfold CopyPasteStep.
    rewrite Zlength_app, Zlength_sublist by lia. lia. }
  assert (HM : Zlength (Znth (i+1) states inhabitant) <= 200000 * 2^40).
  { rewrite (Znth_default__copy_safety _ states (i+1) inhabitant nil) by lia.
    pose proof (copy_paste_states_length_pow_bound__copy_state_transition text ops states (i+1) PreH10 PreH3 ltac:(lia)).
    assert (2^(i+1) <= 2^40) by (apply Z.pow_le_mono_r; lia).
    nia. }
  Exists states (before_data ++ length :: nil).
  split_pure_spatial.
  - unfold store_string. repeat progress cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    eapply StateLengthsPrefix_snoc__copy_transition; eauto.
Qed.

Lemma proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Proof.
LLM_pre_process ltac:(lia || int_auto).
  assert (i = c) by lia. subst i.
  Exists states before_data (@nil Z).
  split_pure_spatial.
  - sep_apply_l_atomic (CharArray.undef_full_to_undef_seg answers q).
    rewrite CharArray.seg_empty. cancel.
    split_pure_spatial; [cancel | dump_pre_spatial; reflexivity].
  - split_pures; dump_pre_spatial; try assumption; try lia.
    unfold AnswerPrefix. split; [lia |]. split; [reflexivity | intros j Hj; lia].
Qed.

Lemma proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (backtrack_start__backtrack_transitions text ops queries_data states z PreH9 PreH10 ltac:(lia)) as [HB HK].
  rewrite <- PreH11 in HB.
  Exists states before_data out.
  unfold store_string.
  split_pure_spatial; [solve [repeat progress cancel] |].
  split_pures; dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_solver_entail_wit_5 : solver_entail_wit_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (backtrack_finish__backtrack_transitions text ops states (Znth z queries_data 0) i k PreH10 PreH23 PreH1) as [HK HF].
  Exists states before_data out.
  split_pure_spatial; [solve [repeat progress cancel] |].
  split_pures; dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_solver_entail_wit_6_1 : solver_entail_wit_6_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (proj2 PreH17 i ltac:(lia)) as Hbefore.
  pose proof (proj1 (PreH16 i ltac:(lia))) as Hleft.
  rewrite (Znth_default__copy_safety _ ops i inhabitant (0,0) ltac:(lia)) in Hleft.
  rewrite Z.sub_0_r in PreH1.
  rewrite Hbefore in PreH1.
  pose proof (backtrack_right__backtrack_transitions text ops states (Znth z queries_data 0) i k PreH11 PreH24 ltac:(lia) ltac:(lia)) as HB.
  rewrite Hleft, <- Hbefore in HB.
  pose proof HB as HBbounds.
  unfold BacktrackedPosition in HBbounds.
  destruct HBbounds as [_ [_ [HK _]]].
  replace (i - 1 + 1) with i in HK by lia.
  pose proof (copy_paste_states_length_pow_bound__copy_state_transition text ops states i PreH11 PreH4 ltac:(lia)) as Hbound.
  assert (Hpow : 2 ^ i <= 2 ^ 40) by (apply Z.pow_le_mono_r; lia).
  Exists states before_data out.
  unfold store_string.
  rewrite Z.sub_0_r.
  split_pure_spatial; [solve [repeat progress cancel] |].
  split_pures; dump_pre_spatial; try assumption; try lia; try nia.
Qed.

Lemma proof_of_solver_entail_wit_6_2 : solver_entail_wit_6_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (proj2 PreH17 i ltac:(lia)) as Hbefore.
  rewrite Z.sub_0_r in PreH1.
  rewrite Hbefore in PreH1.
  pose proof (backtrack_left__backtrack_transitions text ops states (Znth z queries_data 0) i k PreH11 PreH24 ltac:(lia) PreH1) as HB.
  Exists states before_data out.
  unfold store_string.
  split_pure_spatial; [solve [repeat progress cancel] |].
  split_pures; dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_solver_entail_wit_7 : solver_entail_wit_7.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 Exists states before_data (out ++ Znth (k-1) (c_string text) 0 :: nil).
 split_pure_spatial.
 - unfold store_string. repeat cancel.
 - split_pures; dump_pre_spatial; try assumption; try lia.
   apply AnswerPrefix_snoc__answer_completion; try assumption; try lia.
   unfold c_string.
   rewrite Znth_app_left__copy_state_transition by lia.
   assumption.
Qed.

Lemma proof_of_solver_entail_wit_8 : solver_entail_wit_8.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 assert (z = q) by lia. subst z.
 Exists states out.
 split_pure_spatial.
 - sep_apply_l_atomic (Int64Array.seg_to_undef_seg (&("before")) 0 c before_data).
   sep_apply_l_atomic (Int64Array.undef_seg_merge_to_undef_full (&("before")) 0 c 40 ltac:(lia)).
   rewrite (CharArray.undef_seg_empty answers q).
   sep_apply_l_atomic (CharArray.seg_to_full answers 0 q out).
   cbn. rewrite !Z.add_0_r, !Z.sub_0_r. repeat cancel.
 - split_pures; dump_pre_spatial; try assumption.
   apply AnswerPrefix_complete__answer_completion.
   replace (Zlength queries_data) with q by lia. assumption.
Qed.

Lemma proof_of_solver_partial_solve_wit_1_pure_split_goal_1 : solver_partial_solve_wit_1_pure_split_goal_1.
Proof.
LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  unfold valid_string, all_ascii, no_inner_nul.
  split; intros j Hj; specialize (PreH11 j Hj); lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_1_pure_split_goal_2 : solver_partial_solve_wit_1_pure_split_goal_2.
Proof.
LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial. change (Zlength text < 2147483647). lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_1_pure : solver_partial_solve_wit_1_pure.
Proof.
aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_1_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_1_pure_split_goal_2.
Qed.

