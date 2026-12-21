From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2001.P1026 Require Import p1026_c_program p1026_goal.
From SimpleC.EE.LLM_bench.NOIP.y2001.P1026 Require Import p1026_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.array2_ext_lib.
Require Import SimpleC.EE.LLM_bench.NOIP.y2001.P1026.p1026_lib.
Local Open Scope sac.

Lemma proof_of_max_words_safety_wit_44_split_goal_1 : max_words_safety_wit_44_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength input_text input_n text_l).
  Intros_p Htext.
  prop_apply_p (IntArray2.full_Zlength input_cnt 201 201 cnt_values).
  Intros_p Hrows.
  prop_apply_p (p1026_full_row_width input_cnt 201 201 cnt_values).
  Intros_p Hshape.
  dump_pre_spatial.
  rewrite (Znth_indep cnt_values (live_l+1) inhabitant nil) by lia.
  rewrite <- (p1026_concat_nth cnt_values 201 (live_l+1) live_r 0 Hshape) by lia.
  pose proof (proj1 (proj2 PreH18) live_r ltac:(lia)) as Hcount.
  pose proof (interval_bounds__numeric_safety text_l (concat words_l) lengths_l ending_values (live_l+1) live_r (Znth ((live_l+1)*201+live_r) (concat cnt_values) 0)
    ltac:(lia) ltac:(lia) ltac:(lia) Hcount) as Hbounds.
  change (Znth ((live_l+1)*201+live_r) (concat cnt_values) 0 + 1 <= 2147483647). lia.
Qed.

Lemma proof_of_max_words_safety_wit_44_split_goal_2 : max_words_safety_wit_44_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength input_text input_n text_l).
  Intros_p Htext.
  prop_apply_p (IntArray2.full_Zlength input_cnt 201 201 cnt_values).
  Intros_p Hrows.
  prop_apply_p (p1026_full_row_width input_cnt 201 201 cnt_values).
  Intros_p Hshape.
  dump_pre_spatial.
  rewrite (Znth_indep cnt_values (live_l+1) inhabitant nil) by lia.
  rewrite <- (p1026_concat_nth cnt_values 201 (live_l+1) live_r 0 Hshape) by lia.
  pose proof (proj1 (proj2 PreH18) live_r ltac:(lia)) as Hcount.
  pose proof (interval_bounds__numeric_safety text_l (concat words_l) lengths_l ending_values (live_l+1) live_r (Znth ((live_l+1)*201+live_r) (concat cnt_values) 0)
    ltac:(lia) ltac:(lia) ltac:(lia) Hcount) as Hbounds.
  change (-2147483648 <= Znth ((live_l+1)*201+live_r) (concat cnt_values) 0 + 1). lia.
Qed.

Lemma proof_of_max_words_safety_wit_44 : max_words_safety_wit_44.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_max_words_safety_wit_44_split_goal_1.
  - Goal_apply proof_of_max_words_safety_wit_44_split_goal_2.
Qed.

Lemma proof_of_max_words_safety_wit_71_split_goal_1 : max_words_safety_wit_71_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength input_text input_n text_l).
  Intros_p Htext.
  prop_apply_p (IntArray2.full_Zlength input_dp 201 41 dp_values).
  Intros_p HdpRows.
  prop_apply_p (IntArray2.full_Zlength input_cnt 201 201 cnt_values).
  Intros_p HcntRows.
  prop_apply_p (p1026_full_row_width input_dp 201 41 dp_values).
  Intros_p HdpShape.
  prop_apply_p (p1026_full_row_width input_cnt 201 201 cnt_values).
  Intros_p HcntShape.
  dump_pre_spatial.
  rewrite (Znth_indep dp_values live_q inhabitant nil),
    (Znth_indep cnt_values live_q inhabitant nil) by lia.
  rewrite <- (p1026_concat_nth dp_values 41 live_q (live_p-1) 0 HdpShape),
    <- (p1026_concat_nth cnt_values 201 live_q (live_i-1) 0 HcntShape) by lia.
  replace (live_q*41+(live_p-1)) with (live_q*41+live_p-1) by lia.
  replace (live_q*201+(live_i-1)) with (live_q*201+live_i-1) by lia.
  pose proof (proj1 (proj1 PreH21 live_q (live_p-1) ltac:(lia) ltac:(lia))
    ltac:(lia)) as Hdp.
  replace (live_q*41+(live_p-1)) with (live_q*41+live_p-1) in Hdp by lia.
  pose proof (value_bounds__numeric_safety _ _ _ _ _ _ Hdp) as HdpBounds.
  pose proof (PreH13 live_q (live_i-1) ltac:(lia) ltac:(lia) ltac:(lia)) as Hcnt.
  replace (live_q*201+(live_i-1)) with (live_q*201+live_i-1) in Hcnt by lia.
  pose proof (interval_bounds__numeric_safety text_l (concat words_l) lengths_l
    ending_values live_q (live_i-1) (Znth (live_q*201+live_i-1) (concat cnt_values) 0) ltac:(lia) ltac:(lia) ltac:(lia) Hcnt) as HcntBounds.
  change (Znth (live_q*41+live_p-1) (concat dp_values) 0 + Znth (live_q*201+live_i-1) (concat cnt_values) 0 <= 2147483647).
  lia.
Qed.

Lemma proof_of_max_words_safety_wit_71_split_goal_2 : max_words_safety_wit_71_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength input_text input_n text_l).
  Intros_p Htext.
  prop_apply_p (IntArray2.full_Zlength input_dp 201 41 dp_values).
  Intros_p HdpRows.
  prop_apply_p (IntArray2.full_Zlength input_cnt 201 201 cnt_values).
  Intros_p HcntRows.
  prop_apply_p (p1026_full_row_width input_dp 201 41 dp_values).
  Intros_p HdpShape.
  prop_apply_p (p1026_full_row_width input_cnt 201 201 cnt_values).
  Intros_p HcntShape.
  dump_pre_spatial.
  rewrite (Znth_indep dp_values live_q inhabitant nil),
    (Znth_indep cnt_values live_q inhabitant nil) by lia.
  rewrite <- (p1026_concat_nth dp_values 41 live_q (live_p-1) 0 HdpShape),
    <- (p1026_concat_nth cnt_values 201 live_q (live_i-1) 0 HcntShape) by lia.
  replace (live_q*41+(live_p-1)) with (live_q*41+live_p-1) by lia.
  replace (live_q*201+(live_i-1)) with (live_q*201+live_i-1) by lia.
  pose proof (proj1 (proj1 PreH21 live_q (live_p-1) ltac:(lia) ltac:(lia))
    ltac:(lia)) as Hdp.
  replace (live_q*41+(live_p-1)) with (live_q*41+live_p-1) in Hdp by lia.
  pose proof (value_bounds__numeric_safety _ _ _ _ _ _ Hdp) as HdpBounds.
  pose proof (PreH13 live_q (live_i-1) ltac:(lia) ltac:(lia) ltac:(lia)) as Hcnt.
  replace (live_q*201+(live_i-1)) with (live_q*201+live_i-1) in Hcnt by lia.
  pose proof (interval_bounds__numeric_safety text_l (concat words_l) lengths_l
    ending_values live_q (live_i-1) (Znth (live_q*201+live_i-1) (concat cnt_values) 0) ltac:(lia) ltac:(lia) ltac:(lia) Hcnt) as HcntBounds.
  change (-2147483648 <= Znth (live_q*41+live_p-1) (concat dp_values) 0 + Znth (live_q*201+live_i-1) (concat cnt_values) 0).
  lia.
Qed.

Lemma proof_of_max_words_safety_wit_71 : max_words_safety_wit_71.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_max_words_safety_wit_71_split_goal_1.
  - Goal_apply proof_of_max_words_safety_wit_71_split_goal_2.
Qed.

Lemma proof_of_max_words_entail_wit_1 : max_words_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst n k s text words lengths ending cnt dp.
  Exists initial_ending_cells (@nil Z) initial_cnt_cells initial_dp_cells.
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia; try reflexivity.
    + intros w Hw. exact (proj1 (PreH21 w Hw)).
    + intros j Hj. split.
      * lia.
      * intros _. apply none_nth__dp_initialization. exact PreH22.
    + intros j Hj. lia.
Qed.

Lemma proof_of_max_words_entail_wit_2 : max_words_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength input_text input_n text_l).
  Intros_p Htext.
  prop_apply_p (IntArray.mixed_full_Zlength input_ending 200
    (replace_Znth live_i (Some input_n) ending_cells)).
  Intros_p Hend.
  rewrite Zlength_replace_Znth in Hend.
  sep_apply (IntArray.mixed_full_split_to_mixed_missing_i input_ending live_i 200
    (replace_Znth live_i (Some input_n) ending_cells) None ltac:(lia)).
  rewrite Znth_replace_Znth_Same by lia.
  cbn [IntArray.mixed_at]. unfold IntArray.at_, IntArray.index_addr, StoreIntAsElement.cell, StoreIntAsElement.sizeA.
  Exists (replace_Znth live_i (Some input_n) ending_cells) ending_values input_n cnt_cells dp_cells.
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia; try reflexivity.
    + apply mixed_extend__earliest_setup; try assumption; lia.
    + apply Znth_replace_Znth_Same. lia.
    + apply scan_init__earliest_setup; try assumption; lia.
Qed.

Lemma proof_of_max_words_entail_wit_3 : max_words_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (proj1 (PreH16 live_w ltac:(lia))) as Hlen.
  sep_apply (IntArray.mixed_full_split_to_mixed_missing_i input_ending live_i 200
    ending_cells None ltac:(lia)).
  rewrite PreH18.
  cbn [IntArray.mixed_at]. unfold IntArray.at_, IntArray.index_addr, StoreIntAsElement.cell, StoreIntAsElement.sizeA.
  Exists ending_cells ending_values current_value cnt_cells dp_cells.
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia; try reflexivity.
    intros j Hj. lia.
Qed.

Lemma proof_of_max_words_entail_wit_4 : max_words_entail_wit_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (PreH21 PreH1) as [Hidx Hcol].
  Exists ending_cells ending_values current_value cnt_cells dp_cells.
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia; try reflexivity.
Qed.

Lemma proof_of_max_words_entail_wit_5 : max_words_entail_wit_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray2.full_Zlength input_words input_s 201 words_l).
  Intros_p Hwords.
  prop_apply_p (p1026_full_row_width input_words input_s 201 words_l).
  Intros_p Hshape.
  sep_apply (IntArray.mixed_full_split_to_mixed_missing_i input_ending live_i 200
    ending_cells None ltac:(lia)).
  rewrite PreH25.
  cbn [IntArray.mixed_at]. unfold IntArray.at_, IntArray.index_addr, StoreIntAsElement.cell, StoreIntAsElement.sizeA.
  Exists ending_cells ending_values current_value cnt_cells dp_cells.
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia; try reflexivity.
    intros j Hj. destruct (Z.eq_dec j live_j) as [->|Hne].
    + rewrite (p1026_concat_nth words_l 201 live_w live_j 0 Hshape) by lia.
        rewrite (Znth_indep words_l live_w inhabitant nil) in PreH1 by lia.
        exact PreH1.
    + apply PreH27. lia.
Qed.

Lemma proof_of_max_words_entail_wit_7_1 : max_words_entail_wit_7_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength input_text input_n text_l).
  Intros_p Htext.
  prop_apply_p (IntArray2.full_Zlength input_words input_s 201 words_l).
  Intros_p Hwords.
  prop_apply_p (p1026_full_row_width input_words input_s 201 words_l).
  Intros_p Hshape.
  prop_apply_p (IntArray.full_Zlength input_lengths input_s lengths_l).
  Intros_p Hlengths.
  assert (Hj : live_j = live_len) by lia.
  assert (Hmatch : WordMatches text_l (concat words_l) lengths_l live_i live_w).
  { apply checked_match__earliest_minimum with (len := live_len); try lia.
    - rewrite (p1026_concat_length words_l 201 Hshape). lia.
    - rewrite <- Hj. assumption. }
  prop_apply_p (IntArray.mixed_missing_i_Zlength input_ending live_i 0 200 ending_cells).
  Intros_p Hend.
  assert (Hi : 0 <= live_i < 200) by lia.
  change (((input_ending + live_i * sizeof(INT))) # Int |-> (live_i + live_len - 1)) with
    (IntArray.mixed_at input_ending live_i (Some (live_i + live_len - 1))).
  sep_apply (IntArray.mixed_missing_i_merge_to_mixed_full input_ending live_i 200
    (Some (live_i + live_len - 1)) ending_cells Hi).
  sep_apply (IntArray.mixed_full_split_to_mixed_missing_i input_ending live_i 200
    (replace_Znth live_i (Some (live_i + live_len - 1)) ending_cells) None Hi).
  rewrite Znth_replace_Znth_Same by lia.
  cbn [IntArray.mixed_at]. unfold IntArray.at_, IntArray.index_addr, StoreIntAsElement.cell, StoreIntAsElement.sizeA.
  Exists (replace_Znth live_i (Some (live_i + live_len - 1)) ending_cells) ending_values (live_i + live_len - 1) cnt_cells dp_cells.
  split_pure_spatial.
  - sep_apply (store_int_undef_store_int (&( "len" ))).
    sep_apply (store_int_undef_store_int (&( "ok" ))).
    sep_apply (store_int_undef_store_int (&( "j" ))).
    cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + apply cells_improve__earliest_minimum with (current := current_value); [lia | lia | assumption].
    + apply Znth_replace_Znth_Same. lia.
    + replace live_len with (Znth live_w lengths_l 0) by lia.
      apply scan_improve__earliest_minimum with (current := current_value); try lia; assumption.
Qed.

Lemma proof_of_max_words_entail_wit_7_2 : max_words_entail_wit_7_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray2.full_Zlength input_words input_s 201 words_l).
  Intros_p Hwords.
  prop_apply_p (p1026_full_row_width input_words input_s 201 words_l).
  Intros_p Hshape.
  sep_apply (IntArray.mixed_full_split_to_mixed_missing_i input_ending live_i 200 ending_cells None ltac:(lia)).
  rewrite PreH25.
  cbn [IntArray.mixed_at]. unfold IntArray.at_, IntArray.index_addr, StoreIntAsElement.cell, StoreIntAsElement.sizeA.
  Exists ending_cells ending_values current_value cnt_cells dp_cells.
  split_pure_spatial.
  - sep_apply (store_int_undef_store_int (&( "len" ))).
    sep_apply (store_int_undef_store_int (&( "ok" ))).
    sep_apply (store_int_undef_store_int (&( "j" ))).
    cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    apply scan_nonmatch__earliest_minimum; [assumption|].
    apply mismatch__earliest_minimum with (j := live_j); [lia|].
    rewrite (p1026_concat_nth words_l 201 live_w live_j 0 Hshape) by lia.
    match type of PreH1 with context [Znth live_w words_l ?d] =>
      rewrite (Znth_indep words_l live_w d nil) in PreH1 by lia
    end.
    exact PreH1.
Qed.

Lemma proof_of_max_words_entail_wit_7_3 : max_words_entail_wit_7_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength input_text input_n text_l).
  Intros_p Htext.
  prop_apply_p (IntArray2.full_Zlength input_words input_s 201 words_l).
  Intros_p Hwords.
  prop_apply_p (p1026_full_row_width input_words input_s 201 words_l).
  Intros_p Hshape.
  prop_apply_p (IntArray.full_Zlength input_lengths input_s lengths_l).
  Intros_p Hlengths.
  assert (Hj : live_j = live_len) by lia.
  assert (Hmatch : WordMatches text_l (concat words_l) lengths_l live_i live_w).
  { apply checked_match__earliest_minimum with (len := live_len); try lia.
    - rewrite (p1026_concat_length words_l 201 Hshape). lia.
    - rewrite <- Hj. assumption. }
  Exists ending_cells ending_values current_value cnt_cells dp_cells.
  split_pure_spatial.
  - sep_apply (store_int_undef_store_int (&( "len" ))).
    sep_apply (store_int_undef_store_int (&( "ok" ))).
    sep_apply (store_int_undef_store_int (&( "j" ))).
    cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    apply scan_keep_match__earliest_minimum; try assumption; lia.
Qed.

Lemma proof_of_max_words_entail_wit_7_4 : max_words_entail_wit_7_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength input_text input_n text_l).
  Intros_p Htext.
  sep_apply (IntArray.mixed_full_split_to_mixed_missing_i input_ending live_i 200 ending_cells None ltac:(lia)).
  rewrite PreH17.
  cbn [IntArray.mixed_at]. unfold IntArray.at_, IntArray.index_addr, StoreIntAsElement.cell, StoreIntAsElement.sizeA.
  Exists ending_cells ending_values current_value cnt_cells dp_cells.
  split_pure_spatial.
  - sep_apply (store_int_undef_store_int (&( "len" ))).
    cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    apply scan_nonmatch__earliest_minimum; [assumption|].
    intros [_ [_ [_ [Hfit _]]]]. lia.
Qed.

Lemma proof_of_max_words_entail_wit_7_5 : max_words_entail_wit_7_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength input_text input_n text_l).
  Intros_p Htext.
  sep_apply (IntArray.mixed_full_split_to_mixed_missing_i input_ending live_i 200 ending_cells None ltac:(lia)).
  rewrite PreH18.
  cbn [IntArray.mixed_at]. unfold IntArray.at_, IntArray.index_addr, StoreIntAsElement.cell, StoreIntAsElement.sizeA.
  Exists ending_cells ending_values current_value cnt_cells dp_cells.
  split_pure_spatial.
  - sep_apply (store_int_undef_store_int (&( "len" ))).
    cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    apply scan_nonmatch__earliest_minimum; [assumption|].
    intros [_ [_ [_ [Hfit _]]]]. lia.
Qed.

Lemma proof_of_max_words_entail_wit_8 : max_words_entail_wit_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength input_lengths input_s lengths_l).
  Intros_p Hlengths.
  prop_apply_p (IntArray.mixed_missing_i_Zlength input_ending live_i 0 200 ending_cells).
  Intros_p Hend.
  assert (Hi : 0 <= live_i < 200) by lia.
  assert (Heq : replace_Znth live_i (Some current_value) ending_cells = ending_cells).
  { apply (proj2 (list_eq_ext _ _ None)).
    rewrite Zlength_replace_Znth. split; [reflexivity|].
    intros j Hj. destruct (Z.eq_dec j live_i) as [->|Hne].
    - rewrite Znth_replace_Znth_Same by lia. symmetry. assumption.
    - rewrite Znth_replace_Znth_Diff by lia. reflexivity. }
  change (((input_ending + live_i * sizeof(INT))) # Int |-> current_value) with
    (IntArray.mixed_at input_ending live_i (Some current_value)).
  sep_apply (IntArray.mixed_missing_i_merge_to_mixed_full input_ending live_i 200
    (Some current_value) ending_cells Hi).
  rewrite Heq.
  Exists ending_cells (ending_values ++ [current_value]) cnt_cells dp_cells.
  split_pure_spatial.
  - sep_apply (store_int_undef_store_int (&( "w" ))). cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + eapply scan_finish__earliest_exit.
      replace (Zlength lengths_l) with live_w by lia. eassumption.
Qed.

Lemma proof_of_max_words_entail_wit_9 : max_words_entail_wit_9.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength input_text input_n text_l).
  Intros_p Htext.
  prop_apply_p (IntArray.mixed_full_Zlength input_ending 200 ending_cells).
  Intros_p Hend.
  assert (Hi : live_i = input_n) by lia.
  assert (Hprefix : sublist 0 input_n ending_cells = map (@Some Z) ending_values).
  { apply mixed_prefix_map__earliest_exit; try lia. rewrite <- Hi. assumption. }
  sep_apply (IntArray.mixed_full_split_to_mixed_seg input_ending input_n 200
    ending_cells ltac:(lia)).
  rewrite Hprefix.
  sep_apply (IntArray.mixed_seg_to_seg input_ending 0 input_n ending_values).
  sep_apply (IntArray.mixed_seg_to_undef_seg input_ending input_n 200
    (sublist input_n 200 ending_cells)).
  Exists ending_cells ending_values cnt_cells dp_cells.
  split_pure_spatial.
  - sep_apply (store_int_undef_store_int (&( "i" ))). cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + unfold EarliestEnd. intros j Hj. eapply PreH16. lia.
    + rewrite <- Hi. assumption.
    + apply count_none__earliest_exit. apply p1026_Forall_concat. assumption.
Qed.

Lemma proof_of_max_words_entail_wit_11_split_goal_1 : max_words_entail_wit_11_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold CountZeroInit in *.
  intros row col Hrow Hcol.
  destruct (PreH16 row col Hrow Hcol) as [Ha Hb].
  split; intros; [apply Ha|apply Hb]; lia.
Qed.

Lemma proof_of_max_words_entail_wit_11 : max_words_entail_wit_11.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_max_words_entail_wit_11_split_goal_1.
Qed.

Lemma proof_of_max_words_entail_wit_12 : max_words_entail_wit_12.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  set (updated := Array2.replace_mixed_row live_l
    (replace_Znth live_r (Some 0) (Znth live_l cnt_cells inhabitant))
    cnt_cells).
  prop_apply_p (IntArray2.mixed_full_Zlength input_cnt 201 201 updated).
  Intros_p Hcount.
  prop_apply_p (p1026_mixed_row_width input_cnt 201 201 updated).
  Intros_p Hwidth.
  assert (Hrows : Zlength cnt_cells = 201).
  { unfold updated, Array2.replace_mixed_row in Hcount.
    rewrite Zlength_replace_Znth in Hcount. exact Hcount. }
  assert (Hrowindex : 0 <= live_l < Zlength cnt_cells) by lia.
  assert (Hcolindex : 0 <= live_r < 201) by lia.
  assert (Holdwidth : Forall (fun row => Zlength row = 201) cnt_cells).
  { exact (matrix_shape_before_write__count_initialization
      cnt_cells inhabitant live_l live_r (Some 0) 201 Hrowindex Hwidth). }
  assert (Hflat : concat updated =
      replace_Znth (live_l * 201 + live_r) (Some 0) (concat cnt_cells)).
  { unfold updated, Array2.replace_mixed_row.
    rewrite (Znth_indep cnt_cells live_l inhabitant nil Hrowindex).
    apply p1026_concat_replace; assumption. }
  assert (Hstep : CountZeroInit (concat updated) live_l (live_r + 1)).
  { rewrite Hflat. apply step_zero__count_initialization; try assumption.
    - rewrite (p1026_concat_length cnt_cells 201 Holdwidth), Hrows. reflexivity.
    - lia. }
  Exists ending_cells ending_values updated dp_cells.
  split_pure_spatial.
  - cancel (IntArray2.mixed_full input_cnt 201 201 updated). cancel.
  - split_pures; dump_pre_spatial; try assumption; lia.
Qed.

Lemma proof_of_max_words_entail_wit_13 : max_words_entail_wit_13.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength input_text input_n text_l).
  Intros_p Htext.
  prop_apply_p (IntArray2.mixed_full_Zlength input_cnt 201 201 cnt_cells).
  Intros_p Hcount.
  prop_apply_p (p1026_mixed_row_width input_cnt 201 201 cnt_cells).
  Intros_p Hwidth.
  set (zero_values := repeat (repeat 0 201) 201).
  assert (Hzflat : concat zero_values = repeat 0 (Z.to_nat 40401)).
  { unfold zero_values. rewrite repeat_rows_concat__count_initialization.
    reflexivity. }
  assert (Hzlen : Zlength (concat zero_values) = 201 * 201).
  { rewrite Hzflat, zero_length__count_initialization, Z2Nat.id by lia.
    reflexivity. }
  assert (Hcells : cnt_cells = Array2.some_rows zero_values).
  { apply (p1026_concat_injective _ _ 201).
    - unfold Array2.some_rows. rewrite Zlength_map, Hcount.
      unfold zero_values. rewrite Zlength_correct, repeat_length.
      reflexivity.
    - exact Hwidth.
    - unfold Array2.some_rows. apply Forall_forall.
      intros row Hin. apply in_map_iff in Hin.
      destruct Hin as [values [<- Hvalues]].
      unfold zero_values in Hvalues.
      apply repeat_spec in Hvalues. subst values.
      rewrite Zlength_map, zero_length__count_initialization. reflexivity.
    - unfold Array2.some_rows. rewrite <- concat_map, Hzflat.
      apply zero_cells__count_initialization.
      + rewrite (p1026_concat_length cnt_cells 201 Hwidth), Hcount. reflexivity.
      + replace 201 with live_l by lia. exact PreH14. }
  assert (Hzready : IntervalTableReady text_l (concat words_l) lengths_l
      ending_values (concat zero_values) (input_n - 1)).
  { rewrite Hzflat. apply ready_zero__count_initialization; auto; lia. }
  assert (Hzdiag : forall row, 1 <= row <= input_n ->
      Znth (row - 1) (Znth row zero_values nil) 0 = 0).
  { intros row Hrow. unfold zero_values.
    rewrite (Znth_repeat_lt nil 201 row (repeat 0 201))
      by (change (0 <= row < 201); lia).
    apply Znth_repeat. }
  clearbody zero_values.
  rewrite Hcells.
  sep_apply_l_atomic (Array2Convert.int_mixed_full_to_full input_cnt 201 201 zero_values).
  Exists ending_cells ending_values zero_values dp_cells.
  split_pure_spatial.
  - cancel (IntArray2.full input_cnt 201 201 zero_values). cancel.
  - split_pures; dump_pre_spatial;
      first [assumption | intros row [Hlo Hhi]; exact (Hzdiag row Hlo Hhi) | lia].
Qed.

Lemma proof_of_max_words_entail_wit_14_split_goal_1 : max_words_entail_wit_14_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH15 as [Hdone Hnext].
  split; [exact Hdone|]. split.
  - intros j Hj. apply Hnext; lia.
  - intros j Hj. lia.
Qed.

Lemma proof_of_max_words_entail_wit_14 : max_words_entail_wit_14.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_max_words_entail_wit_14_split_goal_1.
Qed.

Lemma proof_of_max_words_entail_wit_15_1 : max_words_entail_wit_15_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength input_text input_n text_l).
  Intros_p Htext.
  match goal with
  | |- context [IntArray2.full input_cnt 201 201 ?updated] =>
      set (new_rows := updated) in *
  end.
  prop_apply_p (IntArray2.full_Zlength input_cnt 201 201 new_rows).
  Intros_p Hrows.
  prop_apply_p (p1026_full_row_width input_cnt 201 201 new_rows).
  Intros_p Hshape.
  assert (Holdrows : Zlength cnt_values = 201).
  { unfold new_rows in Hrows. rewrite Zlength_replace_Znth in Hrows. exact Hrows. }
  assert (Holdshape : Forall (fun row => Zlength row = 201) cnt_values).
  { apply (proj2 (Forall_nth _ _)).
    intros k default Hk.
    replace k with (Z.to_nat (Z.of_nat k)) by lia.
    change (Zlength (Znth (Z.of_nat k) cnt_values default) = 201).
    assert (Hk' : 0 <= Z.of_nat k < 201) by (rewrite Zlength_correct in Holdrows; lia).
    pose proof (proj1 (Forall_nth _ _) Hshape k default ltac:(rewrite Zlength_correct in Hrows; lia)) as Hwidth.
    replace k with (Z.to_nat (Z.of_nat k)) in Hwidth by lia.
    change (Zlength (Znth (Z.of_nat k) new_rows default) = 201) in Hwidth.
    unfold new_rows in Hwidth.
    destruct (Z.eq_dec (Z.of_nat k) live_l) as [Heq|Hne].
    - rewrite Heq in *.
      rewrite Znth_replace_Znth_Same in Hwidth by lia.
      rewrite Zlength_replace_Znth in Hwidth.
      rewrite (Znth_indep cnt_values live_l inhabitant default) in Hwidth by lia.
      exact Hwidth.
    - rewrite Znth_replace_Znth_Diff in Hwidth by lia. exact Hwidth. }
  assert (Hflat : concat new_rows = replace_Znth (live_l*201+live_r)
    (Znth ((live_l+1)*201+live_r) (concat cnt_values) 0 + 1) (concat cnt_values)).
  { unfold new_rows.
    rewrite (Znth_indep cnt_values live_l inhabitant nil) by lia.
    rewrite (Znth_indep cnt_values (live_l+1) inhabitant nil) by lia.
    rewrite <- (p1026_concat_nth cnt_values 201 (live_l+1) live_r 0 Holdshape) by lia.
    apply p1026_concat_replace; [exact Holdshape|lia|lia]. }
  Exists ending_cells ending_values new_rows dp_cells.
  split_pure_spatial.
  - sep_apply (store_int_undef_store_int (&( "v" ))). cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + rewrite Hflat, Zlength_replace_Znth. exact PreH13.
    + rewrite Hflat. apply row_update__interval_rows; try lia; try exact PreH18.
      pose proof (proj1 (proj2 PreH18) live_r ltac:(lia)) as Hold.
      apply (proj1 (interval_step__interval_rows text_l (concat words_l) lengths_l ending_values live_l live_r _ PreH11 ltac:(lia) ltac:(lia) Hold)).
      rewrite Z.sub_0_r in PreH1. lia.
    + intros a Ha.
      rewrite <- (p1026_concat_nth new_rows 201 a (a-1) 0 Hshape) by lia.
      rewrite Hflat.
      replace (a*201+(a-1)) with (a*201+a-1) by lia.
      apply diagonal_update__interval_rows with (n := input_n); try lia.
      intros b Hb.
      replace (b*201+b-1) with (b*201+(b-1)) by lia.
      rewrite (p1026_concat_nth cnt_values 201 b (b-1) 0 Holdshape) by lia.
      apply PreH19. lia.
Qed.

Lemma proof_of_max_words_entail_wit_15_2 : max_words_entail_wit_15_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength input_text input_n text_l).
  Intros_p Htext.
  match goal with
  | |- context [IntArray2.full input_cnt 201 201 ?updated] =>
      set (new_rows := updated) in *
  end.
  prop_apply_p (IntArray2.full_Zlength input_cnt 201 201 new_rows).
  Intros_p Hrows.
  prop_apply_p (p1026_full_row_width input_cnt 201 201 new_rows).
  Intros_p Hshape.
  assert (Holdrows : Zlength cnt_values = 201).
  { unfold new_rows in Hrows. rewrite Zlength_replace_Znth in Hrows. exact Hrows. }
  assert (Holdshape : Forall (fun row => Zlength row = 201) cnt_values).
  { apply (proj2 (Forall_nth _ _)).
    intros k default Hk.
    replace k with (Z.to_nat (Z.of_nat k)) by lia.
    change (Zlength (Znth (Z.of_nat k) cnt_values default) = 201).
    assert (Hk' : 0 <= Z.of_nat k < 201) by (rewrite Zlength_correct in Holdrows; lia).
    pose proof (proj1 (Forall_nth _ _) Hshape k default ltac:(rewrite Zlength_correct in Hrows; lia)) as Hwidth.
    replace k with (Z.to_nat (Z.of_nat k)) in Hwidth by lia.
    change (Zlength (Znth (Z.of_nat k) new_rows default) = 201) in Hwidth.
    unfold new_rows in Hwidth.
    destruct (Z.eq_dec (Z.of_nat k) live_l) as [Heq|Hne].
    - rewrite Heq in *.
      rewrite Znth_replace_Znth_Same in Hwidth by lia.
      rewrite Zlength_replace_Znth in Hwidth.
      rewrite (Znth_indep cnt_values live_l inhabitant default) in Hwidth by lia.
      exact Hwidth.
    - rewrite Znth_replace_Znth_Diff in Hwidth by lia. exact Hwidth. }
  assert (Hflat : concat new_rows = replace_Znth (live_l*201+live_r)
    (Znth ((live_l+1)*201+live_r) (concat cnt_values) 0) (concat cnt_values)).
  { unfold new_rows.
    rewrite (Znth_indep cnt_values live_l inhabitant nil) by lia.
    rewrite (Znth_indep cnt_values (live_l+1) inhabitant nil) by lia.
    rewrite <- (p1026_concat_nth cnt_values 201 (live_l+1) live_r 0 Holdshape) by lia.
    apply p1026_concat_replace; [exact Holdshape|lia|lia]. }
  Exists ending_cells ending_values new_rows dp_cells.
  split_pure_spatial.
  - sep_apply (store_int_undef_store_int (&( "v" ))). cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + rewrite Hflat, Zlength_replace_Znth. exact PreH13.
    + rewrite Hflat. apply row_update__interval_rows; try lia; try exact PreH18.
      pose proof (proj1 (proj2 PreH18) live_r ltac:(lia)) as Hold.
      apply (proj2 (interval_step__interval_rows text_l (concat words_l) lengths_l ending_values live_l live_r _ PreH11 ltac:(lia) ltac:(lia) Hold)).
      rewrite Z.sub_0_r in PreH1. lia.
    + intros a Ha.
      rewrite <- (p1026_concat_nth new_rows 201 a (a-1) 0 Hshape) by lia.
      rewrite Hflat.
      replace (a*201+(a-1)) with (a*201+a-1) by lia.
      apply diagonal_update__interval_rows with (n := input_n); try lia.
      intros b Hb.
      replace (b*201+b-1) with (b*201+(b-1)) by lia.
      rewrite (p1026_concat_nth cnt_values 201 b (b-1) 0 Holdshape) by lia.
      apply PreH19. lia.
Qed.

Lemma proof_of_max_words_entail_wit_16 : max_words_entail_wit_16.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength input_text input_n text_l).
  Intros_p Htext.
  prop_apply_p (IntArray2.full_Zlength input_cnt 201 201 cnt_values).
  Intros_p Hrows.
  prop_apply_p (p1026_full_row_width input_cnt 201 201 cnt_values).
  Intros_p Hshape.
  Exists ending_cells ending_values cnt_values dp_cells.
  split_pure_spatial.
  - sep_apply (store_int_undef_store_int (&( "r" ))). cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    apply row_finish__interval_rows with (n := input_n).
    + lia.
    + lia.
    + replace input_n with live_r by lia. exact PreH17.
    + intros a Ha.
      replace (a*201+a-1) with (a*201+(a-1)) by lia.
      rewrite (p1026_concat_nth cnt_values 201 a (a-1) 0 Hshape) by lia.
      apply PreH18. lia.
Qed.

Lemma proof_of_max_words_entail_wit_17_split_goal_1 : max_words_entail_wit_17_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (p1026_Forall_concat _ _ PreH17) as Hnone.
  unfold DPZeroInit. intros i j Hi Hj. split.
  - intros [Hlt | [_ Hlt]]; lia.
  - intros _. apply none_nth__dp_initialization. exact Hnone.
Qed.

Lemma proof_of_max_words_entail_wit_17_split_goal_2 : max_words_entail_wit_17_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Heq : live_l = -1) by lia. rewrite <- Heq.
  exact (proj1 PreH15).
Qed.

Lemma proof_of_max_words_entail_wit_17 : max_words_entail_wit_17.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_max_words_entail_wit_17_split_goal_1.
  - Goal_apply proof_of_max_words_entail_wit_17_split_goal_2.
Qed.

Lemma proof_of_max_words_entail_wit_19_split_goal_1 : max_words_entail_wit_19_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hj : live_j = 41) by lia. subst live_j.
  intros row col Hr Hc. specialize (PreH18 row col Hr Hc).
  destruct PreH18 as [Hz Hnone]. split; intro Hpart.
  - apply Hz. destruct (Z.eq_dec row live_i); lia.
  - apply Hnone. lia.
Qed.

Lemma proof_of_max_words_entail_wit_19 : max_words_entail_wit_19.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_max_words_entail_wit_19_split_goal_1.
Qed.

Lemma proof_of_max_words_entail_wit_20 : max_words_entail_wit_20.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold Array2.replace_mixed_row.
  match goal with
  | |- context [IntArray2.mixed_full input_dp 201 41 ?updated] =>
      set (new_rows := updated) in *
  end.
  prop_apply_p (IntArray2.mixed_full_Zlength input_dp 201 41 new_rows).
  Intros_p Hrows.
  prop_apply_p (p1026_mixed_row_width input_dp 201 41 new_rows).
  Intros_p Hshape.
  assert (Holdrows : Zlength dp_cells = 201).
  { unfold new_rows in Hrows. rewrite Zlength_replace_Znth in Hrows. exact Hrows. }
  assert (Holdshape : Forall (fun row => Zlength row = 41) dp_cells).
  { apply (proj2 (Forall_nth _ _)).
    intros k default Hk.
    replace k with (Z.to_nat (Z.of_nat k)) by lia.
    change (Zlength (Znth (Z.of_nat k) dp_cells default) = 41).
    assert (Hk' : 0 <= Z.of_nat k < 201) by (rewrite Zlength_correct in Holdrows; lia).
    pose proof (proj1 (Forall_nth _ _) Hshape k default
      ltac:(rewrite Zlength_correct in Hrows; lia)) as Hwidth.
    replace k with (Z.to_nat (Z.of_nat k)) in Hwidth by lia.
    change (Zlength (Znth (Z.of_nat k) new_rows default) = 41) in Hwidth.
    unfold new_rows in Hwidth.
    destruct (Z.eq_dec (Z.of_nat k) live_i) as [Heq|Hne].
    - rewrite Heq in *.
      rewrite Znth_replace_Znth_Same in Hwidth by lia.
      rewrite Zlength_replace_Znth in Hwidth.
      rewrite (Znth_indep dp_cells live_i inhabitant default) in Hwidth by lia.
      exact Hwidth.
    - rewrite Znth_replace_Znth_Diff in Hwidth by lia. exact Hwidth. }
  Exists ending_cells ending_values cnt_values new_rows.
  split_pure_spatial.
  - unfold new_rows. repeat progress cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    unfold new_rows.
    rewrite (Znth_indep dp_cells live_i inhabitant nil) by lia.
    rewrite (p1026_concat_replace dp_cells 41 live_i live_j (Some 0) Holdshape) by lia.
    apply zero_step__dp_initialization; try lia; try exact PreH18.
    rewrite (p1026_concat_length dp_cells 41 Holdshape), Holdrows. reflexivity.
Qed.

Lemma proof_of_max_words_entail_wit_21 : max_words_entail_wit_21.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength input_text input_n text_l).
  Intros_p Htext.
  prop_apply_p (IntArray2.mixed_full_Zlength input_dp 201 41 dp_cells).
  Intros_p Hrows.
  prop_apply_p (p1026_mixed_row_width input_dp 201 41 dp_cells).
  Intros_p Hshape.
  assert (Hi : live_i = 201) by lia.
  assert (Hflat : concat dp_cells = map (@Some Z) (repeat 0 8241)).
  { apply initialized_cells__outer_dp_boundary.
    - rewrite (p1026_concat_length dp_cells 41 Hshape), Hrows. reflexivity.
    - rewrite <- Hi. exact PreH16. }
  assert (Hrepeat : forall (A : Type) (val : A) (n width : nat),
    concat (repeat (repeat val width) n) = repeat val (n * width)).
  { intros A val n width. induction n as [|n IH].
    - reflexivity.
    - change (repeat val width ++ concat (repeat (repeat val width) n) =
        repeat val (width + n * width)).
      rewrite IH, repeat_app. reflexivity. }
  set (table := repeat (repeat 0 41) 201).
  assert (Htable : concat table = repeat 0 8241).
  { unfold table. rewrite Hrepeat. reflexivity. }
  assert (Heq : dp_cells = Array2.some_rows table).
  { apply p1026_concat_injective with (width := 41).
    - unfold Array2.some_rows, table. rewrite Hrows, map_repeat, Zlength_correct, repeat_length.
      reflexivity.
    - exact Hshape.
    - unfold Array2.some_rows, table. rewrite map_repeat.
      apply Forall_forall. intros row Hrow. apply repeat_spec in Hrow. subst row.
      rewrite Zlength_map, Zlength_correct, repeat_length. reflexivity.
    - unfold Array2.some_rows, table. rewrite Hflat, !map_repeat, Hrepeat.
      reflexivity. }
  rewrite Heq.
  sep_apply (Array2Convert.int_mixed_full_to_full input_dp 201 41 table).
  Exists ending_cells ending_values cnt_values table.
  split_pure_spatial.
  - sep_apply (store_int_undef_store_int (&( "i" ))). cancel.
  - pose proof (zero_table__outer_dp_boundary text_l (concat words_l) lengths_l
      input_n input_k Htext ltac:(lia) ltac:(lia)) as [Hdone [Hstart Hfuture]].
    split_pures; dump_pre_spatial; try assumption; try lia;
      rewrite Htable; try assumption.
    + rewrite Zlength_correct, repeat_length. reflexivity.
    + intros _. exact Hstart.
Qed.

Lemma proof_of_max_words_entail_wit_23_split_goal_1 : max_words_entail_wit_23_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold DPBestPrefix. apply max_char__dp_candidates.
  split; [lia|]. split; [|left; reflexivity].
  intros x [[Hone _] | [_ [q [Hq _]]]]; lia.
Qed.

Lemma proof_of_max_words_entail_wit_23 : max_words_entail_wit_23.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_max_words_entail_wit_23_split_goal_1.
Qed.

Lemma proof_of_max_words_entail_wit_24_1 : max_words_entail_wit_24_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength input_text input_n text_l).
  Intros_p Htext.
  prop_apply_p (IntArray2.full_Zlength input_dp 201 41 dp_values).
  Intros_p HdpRows.
  prop_apply_p (IntArray2.full_Zlength input_cnt 201 201 cnt_values).
  Intros_p HcntRows.
  prop_apply_p (p1026_full_row_width input_dp 201 41 dp_values).
  Intros_p HdpShape.
  prop_apply_p (p1026_full_row_width input_cnt 201 201 cnt_values).
  Intros_p HcntShape.
  Exists ending_cells ending_values cnt_values dp_values.
  split_pure_spatial.
  - sep_apply (store_int_undef_store_int (&( "v" ))). cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
  rewrite (Znth_indep dp_values live_q inhabitant nil),
    (Znth_indep cnt_values live_q inhabitant nil) in * by lia.
  rewrite <- (p1026_concat_nth dp_values 41 live_q (live_p-1) 0 HdpShape),
    <- (p1026_concat_nth cnt_values 201 live_q (live_i-1) 0 HcntShape) in * by lia.
  replace (live_q*41+(live_p-1)) with (live_q*41+live_p-1) in * by lia.
  replace (live_q*201+(live_i-1)) with (live_q*201+live_i-1) in * by lia.
  pose proof (best_step__dp_candidates text_l (concat words_l) lengths_l ending_values
    (concat dp_values) (concat cnt_values) live_i live_p live_q live_best
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH22 PreH14 PreH24) as Hbest.
  rewrite Z.max_r in Hbest by lia.
  exact Hbest.
Qed.

Lemma proof_of_max_words_entail_wit_24_2 : max_words_entail_wit_24_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength input_text input_n text_l).
  Intros_p Htext.
  prop_apply_p (IntArray2.full_Zlength input_dp 201 41 dp_values).
  Intros_p HdpRows.
  prop_apply_p (IntArray2.full_Zlength input_cnt 201 201 cnt_values).
  Intros_p HcntRows.
  prop_apply_p (p1026_full_row_width input_dp 201 41 dp_values).
  Intros_p HdpShape.
  prop_apply_p (p1026_full_row_width input_cnt 201 201 cnt_values).
  Intros_p HcntShape.
  Exists ending_cells ending_values cnt_values dp_values.
  split_pure_spatial.
  - sep_apply (store_int_undef_store_int (&( "v" ))). cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
  rewrite (Znth_indep dp_values live_q inhabitant nil),
    (Znth_indep cnt_values live_q inhabitant nil) in PreH1 by lia.
  rewrite <- (p1026_concat_nth dp_values 41 live_q (live_p-1) 0 HdpShape),
    <- (p1026_concat_nth cnt_values 201 live_q (live_i-1) 0 HcntShape) in PreH1 by lia.
  replace (live_q*41+(live_p-1)) with (live_q*41+live_p-1) in PreH1 by lia.
  replace (live_q*201+(live_i-1)) with (live_q*201+live_i-1) in PreH1 by lia.
  pose proof (best_step__dp_candidates text_l (concat words_l) lengths_l ending_values
    (concat dp_values) (concat cnt_values) live_i live_p live_q live_best
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH22 PreH14 PreH24) as Hbest.
  rewrite Z.max_l in Hbest by lia.
  exact Hbest.
Qed.

Lemma proof_of_max_words_entail_wit_25_1 : max_words_entail_wit_25_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength input_text input_n text_l).
  Intros_p Htext.
  match goal with
  | |- context [IntArray2.full input_dp 201 41 ?updated] =>
      set (new_rows := updated) in *
  end.
  prop_apply_p (IntArray2.full_Zlength input_dp 201 41 new_rows).
  Intros_p Hrows.
  prop_apply_p (p1026_full_row_width input_dp 201 41 new_rows).
  Intros_p Hshape.
  assert (Holdrows : Zlength dp_values = 201).
  { unfold new_rows in Hrows. rewrite Zlength_replace_Znth in Hrows. exact Hrows. }
  assert (Holdshape : Forall (fun row => Zlength row = 41) dp_values).
  { apply (proj2 (Forall_nth _ _)).
    intros k default Hk.
    replace k with (Z.to_nat (Z.of_nat k)) by lia.
    change (Zlength (Znth (Z.of_nat k) dp_values default) = 41).
    assert (Hk' : 0 <= Z.of_nat k < 201) by (rewrite Zlength_correct in Holdrows; lia).
    pose proof (proj1 (Forall_nth _ _) Hshape k default
      ltac:(rewrite Zlength_correct in Hrows; lia)) as Hwidth.
    replace k with (Z.to_nat (Z.of_nat k)) in Hwidth by lia.
    change (Zlength (Znth (Z.of_nat k) new_rows default) = 41) in Hwidth.
    unfold new_rows in Hwidth.
    destruct (Z.eq_dec (Z.of_nat k) live_i) as [Heq|Hne].
    - rewrite Heq in *.
      rewrite Znth_replace_Znth_Same in Hwidth by lia.
      rewrite Zlength_replace_Znth in Hwidth.
      rewrite (Znth_indep dp_values live_i inhabitant default) in Hwidth by lia.
      exact Hwidth.
    - rewrite Znth_replace_Znth_Diff in Hwidth by lia. exact Hwidth. }
  assert (Hflat : concat new_rows = replace_Znth (live_i*41+live_p) (Znth (live_i-1) (Znth 0 cnt_values inhabitant) 0)
    (concat dp_values)).
  { unfold new_rows.
    rewrite (Znth_indep dp_values live_i inhabitant nil) by lia.
    apply p1026_concat_replace; [exact Holdshape|lia|lia]. }
  prop_apply_p (IntArray2.full_Zlength input_cnt 201 201 cnt_values).
  Intros_p HcntRows.
  prop_apply_p (p1026_full_row_width input_cnt 201 201 cnt_values).
  Intros_p HcntShape.
  assert (Hvalue : ExactSegmentsValue text_l (concat words_l) lengths_l live_i live_p (Znth (live_i-1) (Znth 0 cnt_values inhabitant) 0)).
  { rewrite PreH1.
    apply partition_one_value__dp_commit with (ending := ending_values); try assumption; try lia.
    rewrite (Znth_indep cnt_values 0 inhabitant nil) by lia.
    rewrite <- (p1026_concat_nth cnt_values 201 0 (live_i-1) 0 HcntShape) by lia.
    apply PreH14; lia. }
  Exists ending_cells ending_values cnt_values new_rows.
  split_pure_spatial.
  - sep_apply (store_int_undef_store_int (&( "best" ))).
    repeat progress cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + rewrite Hflat, Zlength_replace_Znth. assumption.
    + rewrite Hflat. apply table_update_prefix_general__dp_commit with (n := input_n);
        try assumption; lia.
    + rewrite Hflat. apply table_update_future__dp_commit; try assumption; lia.
Qed.

Lemma proof_of_max_words_entail_wit_25_2 : max_words_entail_wit_25_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength input_text input_n text_l).
  Intros_p Htext.
  match goal with
  | |- context [IntArray2.full input_dp 201 41 ?updated] =>
      set (new_rows := updated) in *
  end.
  prop_apply_p (IntArray2.full_Zlength input_dp 201 41 new_rows).
  Intros_p Hrows.
  prop_apply_p (p1026_full_row_width input_dp 201 41 new_rows).
  Intros_p Hshape.
  assert (Holdrows : Zlength dp_values = 201).
  { unfold new_rows in Hrows. rewrite Zlength_replace_Znth in Hrows. exact Hrows. }
  assert (Holdshape : Forall (fun row => Zlength row = 41) dp_values).
  { apply (proj2 (Forall_nth _ _)).
    intros k default Hk.
    replace k with (Z.to_nat (Z.of_nat k)) by lia.
    change (Zlength (Znth (Z.of_nat k) dp_values default) = 41).
    assert (Hk' : 0 <= Z.of_nat k < 201) by (rewrite Zlength_correct in Holdrows; lia).
    pose proof (proj1 (Forall_nth _ _) Hshape k default
      ltac:(rewrite Zlength_correct in Hrows; lia)) as Hwidth.
    replace k with (Z.to_nat (Z.of_nat k)) in Hwidth by lia.
    change (Zlength (Znth (Z.of_nat k) new_rows default) = 41) in Hwidth.
    unfold new_rows in Hwidth.
    destruct (Z.eq_dec (Z.of_nat k) live_i) as [Heq|Hne].
    - rewrite Heq in *.
      rewrite Znth_replace_Znth_Same in Hwidth by lia.
      rewrite Zlength_replace_Znth in Hwidth.
      rewrite (Znth_indep dp_values live_i inhabitant default) in Hwidth by lia.
      exact Hwidth.
    - rewrite Znth_replace_Znth_Diff in Hwidth by lia. exact Hwidth. }
  assert (Hflat : concat new_rows = replace_Znth (live_i*41+live_p) live_best
    (concat dp_values)).
  { unfold new_rows.
    rewrite (Znth_indep dp_values live_i inhabitant nil) by lia.
    apply p1026_concat_replace; [exact Holdshape|lia|lia]. }
  assert (Hvalue : ExactSegmentsValue text_l (concat words_l) lengths_l live_i live_p live_best).
  { eapply partition_recurrence_general__dp_commit; [exact PreH10|lia|].
    replace live_q with live_i in PreH23 by lia. exact PreH23. }
  Exists ending_cells ending_values cnt_values new_rows.
  split_pure_spatial.
  - sep_apply (store_int_undef_store_int (&( "best" ))).
    sep_apply (store_int_undef_store_int (&( "q" ))).
    repeat progress cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + rewrite Hflat, Zlength_replace_Znth. assumption.
    + rewrite Hflat. apply table_update_prefix_general__dp_commit with (n := input_n);
        try assumption; lia.
    + rewrite Hflat. apply table_update_future__dp_commit; try assumption; lia.
Qed.

Lemma proof_of_max_words_entail_wit_26 : max_words_entail_wit_26.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength input_text input_n text_l).
  Intros_p Htext.
  assert (Hi : live_i = input_n+1) by lia.
  assert (Hprefix : DPTablePrefix text_l (concat words_l) lengths_l
     (concat dp_values) live_p (input_n+1)).
  { rewrite <- Hi. exact PreH19. }
  pose proof (complete_column__outer_dp_boundary text_l (concat words_l) lengths_l
    (concat dp_values) input_n input_k live_p Htext ltac:(lia) ltac:(lia)
    Hprefix PreH20) as [Hdone Hnext].
  Exists ending_cells ending_values cnt_values dp_values.
  split_pure_spatial.
  - sep_apply (store_int_undef_store_int (&( "i" ))). cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    intros row col Hr Hc. apply PreH20; lia.
Qed.

Lemma proof_of_max_words_return_wit_1 : max_words_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray2.full_Zlength input_dp 201 41 dp_values).
  Intros_p Hrows.
  prop_apply_p (p1026_full_row_width input_dp 201 41 dp_values).
  Intros_p Hshape.
  sep_apply (IntArray.seg_to_mixed_seg input_ending 0 input_n ending_values).
  sep_apply (IntArray.undef_seg_to_mixed_seg input_ending input_n 200).
  sep_apply (IntArray.mixed_seg_merge_to_mixed_full input_ending 0 input_n 200
    (map (@Some Z) ending_values) (repeat None (Z.to_nat (200-input_n))) ltac:(lia)).
  replace (200-0) with 200 by lia.
  rewrite Z.mul_0_l, Z.add_0_r.
  Exists (map (@Some Z) ending_values ++ repeat None (Z.to_nat (200-input_n)))
    ending_values cnt_values dp_values.
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; try assumption.
    + unfold MaximumWordCount.
      rewrite (Znth_indep dp_values input_n inhabitant nil) by lia.
      rewrite <- (p1026_concat_nth dp_values 41 input_n input_k 0 Hshape) by lia.
      exact (proj1 (PreH17 input_n input_k ltac:(lia) ltac:(lia)) ltac:(lia)).
    + apply prefix_padding__final_result; [assumption|lia].
Qed.

