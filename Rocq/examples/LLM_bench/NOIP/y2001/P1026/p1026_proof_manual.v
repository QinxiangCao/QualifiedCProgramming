From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2001.P1026 Require Import p1026_goal.
From SimpleC.EE.LLM_bench.NOIP.y2001.P1026 Require Import p1026_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2001.P1026.p1026_lib.
Local Open Scope sac.

Lemma proof_of_max_words_safety_wit_53_split_goal_1 : max_words_safety_wit_53_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength input_text input_n text_l).
  Intros_p Htext.
  destruct PreH18 as [Hdone [Hnext Hrow]].
  pose proof (Hnext live_r ltac:(rewrite Htext; lia)) as Hcount.
  pose proof (interval_bounds__numeric_safety text_l words_l lengths_l ending_values (live_l + 1) live_r (Znth ((live_l + 1) * 201 + live_r) cnt_values 0)
    ltac:(lia) ltac:(lia) ltac:(rewrite Htext; lia) Hcount) as Hbound.
  dump_pre_spatial.
  lia || int_auto.
Qed.

Lemma proof_of_max_words_safety_wit_53_split_goal_2 : max_words_safety_wit_53_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength input_text input_n text_l).
  Intros_p Htext.
  destruct PreH18 as [Hdone [Hnext Hrow]].
  pose proof (Hnext live_r ltac:(rewrite Htext; lia)) as Hcount.
  pose proof (interval_bounds__numeric_safety text_l words_l lengths_l ending_values (live_l + 1) live_r (Znth ((live_l + 1) * 201 + live_r) cnt_values 0)
    ltac:(lia) ltac:(lia) ltac:(rewrite Htext; lia) Hcount) as Hbound.
  dump_pre_spatial.
  lia || int_auto.
Qed.

Lemma proof_of_max_words_safety_wit_53 : max_words_safety_wit_53.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_max_words_safety_wit_53_split_goal_1.
  - Goal_apply proof_of_max_words_safety_wit_53_split_goal_2.
Qed.

Lemma proof_of_max_words_safety_wit_92_split_goal_1 : max_words_safety_wit_92_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength input_text input_n text_l).
  Intros_p Htext.
  destruct PreH21 as [Hdone Hrest].
  pose proof (proj1 (Hdone live_q (live_p - 1) ltac:(lia) ltac:(lia))
    ltac:(rewrite Htext; lia)) as Hvalue.
  pose proof (PreH13 live_q (live_i - 1) ltac:(rewrite Htext; lia)
    ltac:(lia) ltac:(rewrite Htext; lia)) as Hcount.
  pose proof (value_bounds__numeric_safety _ _ _ _ _ _ Hvalue) as Hvb.
  pose proof (interval_bounds__numeric_safety text_l words_l lengths_l ending_values live_q (live_i - 1) (Znth (live_q * 201 + (live_i - 1)) cnt_values 0)
    ltac:(lia) ltac:(lia) ltac:(rewrite Htext; lia) Hcount) as Hcb.
  replace (live_q * 41 + live_p - 1) with (live_q * 41 + (live_p - 1)) by lia.
  replace (live_q * 201 + live_i - 1) with (live_q * 201 + (live_i - 1)) by lia.
  dump_pre_spatial.
  lia || int_auto.
Qed.

Lemma proof_of_max_words_safety_wit_92_split_goal_2 : max_words_safety_wit_92_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength input_text input_n text_l).
  Intros_p Htext.
  destruct PreH21 as [Hdone Hrest].
  pose proof (proj1 (Hdone live_q (live_p - 1) ltac:(lia) ltac:(lia))
    ltac:(rewrite Htext; lia)) as Hvalue.
  pose proof (PreH13 live_q (live_i - 1) ltac:(rewrite Htext; lia)
    ltac:(lia) ltac:(rewrite Htext; lia)) as Hcount.
  pose proof (value_bounds__numeric_safety _ _ _ _ _ _ Hvalue) as Hvb.
  pose proof (interval_bounds__numeric_safety text_l words_l lengths_l ending_values live_q (live_i - 1) (Znth (live_q * 201 + (live_i - 1)) cnt_values 0)
    ltac:(lia) ltac:(lia) ltac:(rewrite Htext; lia) Hcount) as Hcb.
  replace (live_q * 41 + live_p - 1) with (live_q * 41 + (live_p - 1)) by lia.
  replace (live_q * 201 + live_i - 1) with (live_q * 201 + (live_i - 1)) by lia.
  dump_pre_spatial.
  lia || int_auto.
Qed.

Lemma proof_of_max_words_safety_wit_92 : max_words_safety_wit_92.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_max_words_safety_wit_92_split_goal_1.
  - Goal_apply proof_of_max_words_safety_wit_92_split_goal_2.
Qed.

Lemma proof_of_max_words_entail_wit_1 : max_words_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst n k s text words lengths ending cnt dp.
  Exists initial_ending_cells (@nil Z) initial_cnt_cells initial_dp_cells.
  split_pure_spatial; [entailer_with ltac:(lia || int_auto) |].
  split_pures; dump_pre_spatial; try lia; try assumption; try reflexivity.
  - intros w Hw. exact (proj1 (PreH21 w Hw)).
  - unfold MixedPrefixCells. intros i Hi. split; [lia|]. intros _.
    symmetry. eapply SumLib.ZRange.Forall_Znth_Zlength; eauto.
  - unfold EarliestEndPrefix. intros; lia.
Qed.

Lemma proof_of_max_words_entail_wit_2 : max_words_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength input_text input_n text_l). Intros_p Htext.
  prop_apply_p (IntArray.mixed_full_Zlength input_ending 200 (replace_Znth live_i (Some input_n) ending_cells)). Intros_p Hcells.
  rewrite Zlength_replace_Znth in Hcells.
  sep_apply (IntArray.mixed_full_split_to_mixed_missing_i input_ending live_i 200 (replace_Znth live_i (Some input_n) ending_cells) None ltac:(lia)).
  rewrite Znth_replace_Znth_Same by lia. simpl IntArray.mixedstoreA.
  Exists (replace_Znth live_i (Some input_n) ending_cells) ending_values input_n cnt_cells dp_cells.
  split_pure_spatial; [entailer_with ltac:(lia || int_auto) |].
  split_pures; dump_pre_spatial; try assumption; try lia.
  - apply mixed_extend__earliest_setup; auto; lia.
  - rewrite Znth_replace_Znth_Same by lia. reflexivity.
  - apply scan_init__earliest_setup; auto; lia.
Qed.

Lemma proof_of_max_words_entail_wit_3 : max_words_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH16 live_w ltac:(lia)) as Hlen.
  sep_apply (IntArray.mixed_full_split_to_mixed_missing_i input_ending live_i 200 ending_cells None ltac:(lia)).
  rewrite PreH18. simpl IntArray.mixedstoreA.
  Exists ending_cells ending_values current_value cnt_cells dp_cells.
  split_pure_spatial; [entailer_with ltac:(lia || int_auto) |].
  split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia.
  unfold PrefixMatchChecked. intros; lia.
Qed.

Lemma verified_max_words_entail_wit_4 : max_words_entail_wit_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH21 PreH1) as Hbounds.
  Exists ending_cells ending_values current_value cnt_cells dp_cells.
  split_pure_spatial; [entailer_with ltac:(lia || int_auto) |].
  split_pures; dump_pre_spatial; try assumption; lia.
Qed.

Lemma proof_of_max_words_entail_wit_5 : max_words_entail_wit_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH14 live_w ltac:(lia)) as Hlen.
  assert (Hnext : PrefixMatchChecked text_l words_l lengths_l live_i live_w (live_j + 1)).
  { unfold PrefixMatchChecked in *. intros c Hc.
    destruct (Z_lt_ge_dec c live_j).
    - apply PreH28; lia.
    - assert (c = live_j) by lia. subst c. exact PreH1. }
  sep_apply (IntArray.mixed_full_split_to_mixed_missing_i input_ending live_i 200 ending_cells None ltac:(lia)).
  rewrite PreH26. simpl IntArray.mixedstoreA.
  Exists ending_cells ending_values current_value cnt_cells dp_cells.
  split_pure_spatial; [entailer_with ltac:(lia || int_auto) |].
  split_pures; dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_max_words_entail_wit_7_1 : max_words_entail_wit_7_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength input_text input_n text_l).
  Intros_p Htext.
  prop_apply_p (IntArray.full_Zlength input_words (201*input_s) words_l).
  Intros_p Hwords.
  prop_apply_p (IntArray.full_Zlength input_lengths input_s lengths_l).
  Intros_p Hlengths.
  assert (Hmatch : WordMatches text_l words_l lengths_l live_i live_w).
  { apply (checked_match__earliest_minimum text_l words_l lengths_l live_i live_w live_len).
    - lia.
    - lia.
    - exact PreH17.
    - lia.
    - lia.
    - specialize (PreH16 live_w ltac:(lia)). lia.
    - replace live_len with live_j by lia. exact PreH27. }
  prop_apply_p (IntArray.mixed_missing_i_Zlength input_ending live_i 0 200 ending_cells).
  Intros_p Hcellslen.
  set (newcurrent := live_i+live_len-1).
  set (newcells := replace_Znth live_i (Some newcurrent) ending_cells).
  assert (Hcell : Znth live_i newcells None = Some newcurrent).
  { unfold newcells. apply Znth_replace_Znth_Same. lia. }
  assert (Hmixed : MixedPrefixCells newcells (ending_values++[newcurrent]) (live_i+1)).
  { unfold newcells. eapply cells_improve__earliest_minimum; eauto; lia. }
  assert (Hscan : EarliestEndScan text_l words_l lengths_l
      (ending_values++[newcurrent]) live_i (live_w+1) newcurrent).
  { unfold newcurrent. rewrite PreH17.
    eapply scan_improve__earliest_minimum; eauto; lia. }
  pose proof (IntArray.mixed_missing_i_merge_to_mixed_full input_ending live_i 200
    (Some newcurrent) ending_cells ltac:(lia)) as Hmerge.
  unfold IntArray.mixedstoreA in Hmerge.
  sep_apply Hmerge.
  fold newcells.
  sep_apply (IntArray.mixed_full_split_to_mixed_missing_i input_ending live_i 200 newcells None ltac:(lia)).
  rewrite Hcell. unfold IntArray.mixedstoreA, StoreIntAsElement.storeA.
  sep_apply (store_int_undef_store_int (&( "len" )) live_len).
  sep_apply (store_int_undef_store_int (&( "ok" )) live_ok).
  sep_apply (store_int_undef_store_int (&( "j" )) live_j).
  Exists newcells ending_values newcurrent cnt_cells dp_cells.
  split_pure_spatial.
  - cancel (IntArray.full input_text input_n text_l).
    cancel (IntArray.full input_words (201*input_s) words_l).
    cancel (IntArray.full input_lengths input_s lengths_l).
    cancel (IntArray.mixed_missing_i input_ending live_i 0 200 newcells).
    cancel ((input_ending + live_i * sizeof(INT)) # Int |-> newcurrent).
    cancel.
  - split_pures; dump_pre_spatial; first [assumption | lia].
Qed.

Lemma proof_of_max_words_entail_wit_7_2 : max_words_entail_wit_7_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hno : ~ WordMatches text_l words_l lengths_l live_i live_w).
  { eapply mismatch__earliest_minimum with (j:=live_j); [rewrite <- PreH15; lia|exact PreH1]. }
  pose proof (scan_nonmatch__earliest_minimum _ _ _ _ _ _ _ PreH27 Hno) as Hscan.
  sep_apply (IntArray.mixed_full_split_to_mixed_missing_i input_ending live_i 200 ending_cells None ltac:(lia)).
  rewrite PreH26. unfold IntArray.mixedstoreA, StoreIntAsElement.storeA.
  sep_apply (store_int_undef_store_int (&( "len" )) live_len).
  sep_apply (store_int_undef_store_int (&( "ok" )) 0).
  sep_apply (store_int_undef_store_int (&( "j" )) live_j).
  Exists ending_cells ending_values current_value cnt_cells dp_cells.
  split_pure_spatial.
  - cancel (IntArray.full input_text input_n text_l).
    cancel (IntArray.full input_words (201*input_s) words_l).
    cancel (IntArray.full input_lengths input_s lengths_l).
    cancel (IntArray.mixed_missing_i input_ending live_i 0 200 ending_cells).
    cancel ((input_ending + live_i * sizeof(INT)) # Int |-> current_value).
    cancel.
  - split_pures; dump_pre_spatial; first [assumption | lia].
Qed.

Lemma proof_of_max_words_entail_wit_7_3 : max_words_entail_wit_7_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength input_text input_n text_l).
  Intros_p Htext.
  prop_apply_p (IntArray.full_Zlength input_words (201*input_s) words_l).
  Intros_p Hwords.
  prop_apply_p (IntArray.full_Zlength input_lengths input_s lengths_l).
  Intros_p Hlengths.
  assert (Hmatch : WordMatches text_l words_l lengths_l live_i live_w).
  { apply (checked_match__earliest_minimum text_l words_l lengths_l live_i live_w live_len).
    - lia.
    - lia.
    - exact PreH17.
    - lia.
    - lia.
    - specialize (PreH16 live_w ltac:(lia)). lia.
    - replace live_len with live_j by lia. exact PreH27. }
  pose proof (scan_keep_match__earliest_minimum _ _ _ _ _ _ _ PreH26 Hmatch ltac:(lia)) as Hscan.
  sep_apply (store_int_undef_store_int (&( "len" )) live_len).
  sep_apply (store_int_undef_store_int (&( "ok" )) live_ok).
  sep_apply (store_int_undef_store_int (&( "j" )) live_j).
  Exists ending_cells ending_values current_value cnt_cells dp_cells.
  split_pure_spatial.
  - cancel (IntArray.full input_text input_n text_l).
    cancel (IntArray.full input_words (201*input_s) words_l).
    cancel (IntArray.full input_lengths input_s lengths_l).
    cancel (IntArray.mixed_missing_i input_ending live_i 0 200 ending_cells).
    cancel ((input_ending + live_i * sizeof(INT)) # Int |-> current_value).
    cancel.
  - split_pures; dump_pre_spatial; first [assumption | lia].
Qed.

Lemma proof_of_max_words_entail_wit_7_4 : max_words_entail_wit_7_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength input_text input_n text_l).
  Intros_p Htext.
  assert (Hno : ~ WordMatches text_l words_l lengths_l live_i live_w).
  { intros [_ [_ [_ [Hfit _]]]]. rewrite PreH1 in Hfit. lia. }
  pose proof (scan_nonmatch__earliest_minimum _ _ _ _ _ _ _ PreH18 Hno) as Hscan.
  sep_apply (IntArray.mixed_full_split_to_mixed_missing_i input_ending live_i 200 ending_cells None ltac:(lia)).
  rewrite PreH17. unfold IntArray.mixedstoreA, StoreIntAsElement.storeA.
  sep_apply (store_int_undef_store_int (&( "len" )) (Znth live_w lengths_l 0)).
  Exists ending_cells ending_values current_value cnt_cells dp_cells.
  split_pure_spatial.
  - cancel (IntArray.full input_text input_n text_l).
    cancel (IntArray.full input_words (201*input_s) words_l).
    cancel (IntArray.full input_lengths input_s lengths_l).
    cancel (IntArray.mixed_missing_i input_ending live_i 0 200 ending_cells).
    cancel ((input_ending + live_i * sizeof(INT)) # Int |-> current_value).
    cancel.
  - split_pures; dump_pre_spatial; first [assumption | lia].
Qed.

Lemma proof_of_max_words_entail_wit_7_5 : max_words_entail_wit_7_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength input_text input_n text_l).
  Intros_p Htext.
  assert (Hno : ~ WordMatches text_l words_l lengths_l live_i live_w).
  { intros [_ [_ [_ [Hfit _]]]]. lia. }
  pose proof (scan_nonmatch__earliest_minimum _ _ _ _ _ _ _ PreH19 Hno) as Hscan.
  sep_apply (IntArray.mixed_full_split_to_mixed_missing_i input_ending live_i 200 ending_cells None ltac:(lia)).
  rewrite PreH18. unfold IntArray.mixedstoreA, StoreIntAsElement.storeA.
  sep_apply (store_int_undef_store_int (&( "len" )) (Znth live_w lengths_l 0)).
  Exists ending_cells ending_values current_value cnt_cells dp_cells.
  split_pure_spatial.
  - cancel (IntArray.full input_text input_n text_l).
    cancel (IntArray.full input_words (201*input_s) words_l).
    cancel (IntArray.full input_lengths input_s lengths_l).
    cancel (IntArray.mixed_missing_i input_ending live_i 0 200 ending_cells).
    cancel ((input_ending + live_i * sizeof(INT)) # Int |-> current_value).
    cancel.
  - split_pures; dump_pre_spatial; first [assumption | lia].
Qed.

Lemma proof_of_max_words_entail_wit_8 : max_words_entail_wit_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength input_lengths input_s lengths_l).
  Intros_p Hlen.
  assert (Hw : live_w = Zlength lengths_l) by lia.
  assert (Hp : EarliestEndPrefix text_l words_l lengths_l
    (ending_values ++ [current_value]) (live_i+1)).
  { apply scan_finish__earliest_exit with current_value.
    rewrite <- Hw. exact PreH17. }
  Exists ending_cells (ending_values ++ [current_value]) cnt_cells dp_cells.
  sep_apply (store_int_undef_store_int (&("w")) live_w).
  pose proof (IntArray.mixed_missing_i_merge_to_mixed_full input_ending live_i 200
    (Some current_value) ending_cells ltac:(lia)) as Hmerge.
  cbn [IntArray.mixedstoreA StoreIntAsElement.storeA] in Hmerge.
  sep_apply Hmerge.
  rewrite <- PreH16. rewrite replace_Znth_Znth.
  entailer_with ltac:(rewrite ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia || auto).
Qed.

Lemma proof_of_max_words_entail_wit_9 : max_words_entail_wit_9.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : live_i = input_n) by lia. subst live_i. rewrite Hi in *.
  prop_apply_p (IntArray.full_Zlength input_text input_n text_l).
  Intros_p Htext.
  prop_apply_p (IntArray.mixed_full_Zlength input_ending 200 ending_cells).
  Intros_p Hcells.
  assert (Hp : EarliestEnd text_l words_l lengths_l ending_values).
  { unfold EarliestEnd. intros j Hj. apply PreH16. lia. }
  assert (Hmap : sublist 0 input_n ending_cells = map (@Some Z) ending_values).
  { apply mixed_prefix_map__earliest_exit; auto; lia. }
  pose proof (count_none__earliest_exit cnt_cells PreH13) as Hcount.
  Exists ending_cells ending_values cnt_cells dp_cells.
  sep_apply (store_int_undef_store_int (&("i")) input_n).
  sep_apply (IntArray.mixed_full_split_to_mixed_seg input_ending input_n 200 ending_cells ltac:(lia)).
  rewrite Hmap.
  sep_apply (IntArray.mixed_seg_to_seg input_ending 0 input_n ending_values).
  sep_apply (IntArray.mixed_seg_to_undef_seg input_ending input_n 200 (sublist input_n 200 ending_cells)).
  entailer_with ltac:(auto; lia).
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

Lemma proof_of_max_words_entail_wit_12_split_goal_1 : max_words_entail_wit_12_split_goal_1.
Proof. Abort.

Lemma proof_of_max_words_entail_wit_12 : max_words_entail_wit_12.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.mixed_full_Zlength input_cnt (201*201)
    (replace_Znth (live_l*201+live_r) (Some 0) cnt_cells)).
  Intros_p Hlen.
  Exists ending_cells ending_values (replace_Znth (live_l*201+live_r) (Some 0) cnt_cells) dp_cells.
  split_pure_spatial.
  - cancel (IntArray.mixed_full input_dp (201*41) dp_cells).
    cancel (IntArray.mixed_full input_cnt (201*201) (replace_Znth (live_l*201+live_r) (Some 0) cnt_cells)).
    cancel (IntArray.full input_text input_n text_l).
    cancel (IntArray.full input_words (201*input_s) words_l).
    cancel (IntArray.full input_lengths input_s lengths_l).
    cancel (IntArray.seg input_ending 0 input_n ending_values).
    cancel (IntArray.undef_seg input_ending input_n 200).
  -
  split_pures; dump_pre_spatial; try assumption; try lia.
  eapply step_zero__count_initialization; eauto.
  rewrite Zlength_replace_Znth in Hlen. exact Hlen.
Qed.

Lemma proof_of_max_words_entail_wit_13 : max_words_entail_wit_13.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength input_text input_n text_l).
  Intros_p Htext.
  prop_apply_p (IntArray.mixed_full_Zlength input_cnt (201*201) cnt_cells).
  Intros_p Hcnt.
  set (zero_values := repeat 0 (Z.to_nat 40401)).
  assert (Hzlen : Zlength zero_values = 201*201).
  { unfold zero_values. rewrite zero_length__count_initialization, Z2Nat.id by lia. reflexivity. }
  assert (Hzready : IntervalTableReady text_l words_l lengths_l ending_values zero_values (input_n-1)).
  { unfold zero_values. apply ready_zero__count_initialization; auto; lia. }
  assert (Hcells : cnt_cells = map (@Some Z) zero_values).
  { unfold zero_values. apply zero_cells__count_initialization; [exact Hcnt|].
    replace 201 with live_l by lia. exact PreH14. }
  assert (Hzdiag : forall row : Z, 1 <= row <= input_n ->
    Znth (row * 201 + row - 1) zero_values 0 = 0).
  { intros row Hrow. unfold zero_values. rewrite Znth_repeat. reflexivity. }
  clearbody zero_values.
  rewrite Hcells.
  sep_apply_l_atomic (IntArray.mixed_full_to_full input_cnt (201*201) zero_values).
  Exists ending_cells ending_values zero_values dp_cells.
  split_pure_spatial.
  - cancel (IntArray.full input_text input_n text_l).
    cancel (IntArray.full input_words (201*input_s) words_l).
    cancel (IntArray.full input_lengths input_s lengths_l).
    cancel (IntArray.seg input_ending 0 input_n ending_values).
    cancel (IntArray.undef_seg input_ending input_n 200).
    cancel (IntArray.full input_cnt (201*201) zero_values).
    cancel (IntArray.mixed_full input_dp (201*41) dp_cells).
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_max_words_entail_wit_14_split_goal_1 : max_words_entail_wit_14_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH15 as [Hdone Hnext].
  unfold IntervalRowProgress. split; [exact Hdone|]. split.
  - intros high Hhigh. apply Hnext; lia.
  - intros high Hhigh. lia.
Qed.

Lemma proof_of_max_words_entail_wit_14 : max_words_entail_wit_14.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_max_words_entail_wit_14_split_goal_1.
Qed.

Lemma proof_of_max_words_entail_wit_15_1_split_goal_1 : max_words_entail_wit_15_1_split_goal_1.
Proof. Abort.

Lemma proof_of_max_words_entail_wit_15_1_split_goal_2 : max_words_entail_wit_15_1_split_goal_2.
Proof. Abort.

Lemma proof_of_max_words_entail_wit_15_1 : max_words_entail_wit_15_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength input_text input_n text_l).
  Intros_p Htextlen.
  assert (Hnext : IntervalCount text_l words_l lengths_l ending_values (live_l+1) live_r
    (Znth ((live_l+1)*201+live_r) cnt_values 0)).
  { destruct PreH18 as [Hdone [Hnext Hrow]]. apply Hnext; lia. }
  pose proof (interval_step__interval_rows text_l words_l lengths_l ending_values
    live_l live_r (Znth ((live_l+1)*201+live_r) cnt_values 0)
    PreH11 ltac:(lia) ltac:(lia) Hnext) as Hstep.
  destruct Hstep as [Hstep _]. specialize (Hstep ltac:(replace (live_l - 0) with live_l in PreH1 by lia; lia)).
  pose proof (row_update__interval_rows text_l words_l lengths_l ending_values
    cnt_values live_l live_r (Znth ((live_l+1)*201+live_r) cnt_values 0+1)
    ltac:(lia) PreH13 ltac:(lia) ltac:(lia) PreH18 Hstep) as Hprogress.
  pose proof (diagonal_update__interval_rows cnt_values input_n live_l live_r (Znth ((live_l+1)*201+live_r) cnt_values 0+1)
    ltac:(lia) PreH2 PreH8 PreH13 PreH19) as Hdiag.
  assert (Hlength : Zlength (replace_Znth (live_l*201+live_r) (Znth ((live_l+1)*201+live_r) cnt_values 0+1) cnt_values) = 201*201).
  { rewrite Zlength_replace_Znth. exact PreH13. }
  Exists ending_cells ending_values (replace_Znth (live_l*201+live_r) (Znth ((live_l+1)*201+live_r) cnt_values 0+1) cnt_values) dp_cells.
  entailer_with ltac:(eauto; lia).
  apply store_int_undef_store_int.
Qed.

Lemma proof_of_max_words_entail_wit_15_2_split_goal_1 : max_words_entail_wit_15_2_split_goal_1.
Proof. Abort.

Lemma proof_of_max_words_entail_wit_15_2_split_goal_2 : max_words_entail_wit_15_2_split_goal_2.
Proof. Abort.

Lemma proof_of_max_words_entail_wit_15_2 : max_words_entail_wit_15_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength input_text input_n text_l).
  Intros_p Htextlen.
  assert (Hnext : IntervalCount text_l words_l lengths_l ending_values (live_l+1) live_r
    (Znth ((live_l+1)*201+live_r) cnt_values 0)).
  { destruct PreH18 as [Hdone [Hnext Hrow]]. apply Hnext; lia. }
  pose proof (interval_step__interval_rows text_l words_l lengths_l ending_values
    live_l live_r (Znth ((live_l+1)*201+live_r) cnt_values 0)
    PreH11 ltac:(lia) ltac:(lia) Hnext) as Hstep.
  destruct Hstep as [_ Hstep]. specialize (Hstep ltac:(replace (live_l - 0) with live_l in PreH1 by lia; lia)).
  pose proof (row_update__interval_rows text_l words_l lengths_l ending_values
    cnt_values live_l live_r (Znth ((live_l+1)*201+live_r) cnt_values 0)
    ltac:(lia) PreH13 ltac:(lia) ltac:(lia) PreH18 Hstep) as Hprogress.
  pose proof (diagonal_update__interval_rows cnt_values input_n live_l live_r (Znth ((live_l+1)*201+live_r) cnt_values 0)
    ltac:(lia) PreH2 PreH8 PreH13 PreH19) as Hdiag.
  assert (Hlength : Zlength (replace_Znth (live_l*201+live_r) (Znth ((live_l+1)*201+live_r) cnt_values 0) cnt_values) = 201*201).
  { rewrite Zlength_replace_Znth. exact PreH13. }
  Exists ending_cells ending_values (replace_Znth (live_l*201+live_r) (Znth ((live_l+1)*201+live_r) cnt_values 0) cnt_values) dp_cells.
  entailer_with ltac:(eauto; lia).
  apply store_int_undef_store_int.
Qed.

Lemma proof_of_max_words_entail_wit_16_split_goal_1 : max_words_entail_wit_16_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hr : live_r = input_n) by lia. subst live_r.
  eapply row_finish__interval_rows; [|exact (conj PreH13 PreH14)|exact PreH17|exact PreH18].
  eapply ending_text_bound__interval_rows; eauto.
Qed.

Lemma proof_of_max_words_entail_wit_16 : max_words_entail_wit_16.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_max_words_entail_wit_16_split_goal_1.
Qed.

Lemma proof_of_max_words_entail_wit_17_split_goal_1 : max_words_entail_wit_17_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold DPZeroInit. intros row col Hr Hc. split; intro Hf; [lia|].
  apply none_nth__dp_initialization. assumption.
Qed.

Lemma proof_of_max_words_entail_wit_17_split_goal_2 : max_words_entail_wit_17_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (live_l = -1) by lia. subst live_l.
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
  assert (live_j = 41) by lia. subst live_j.
  unfold DPZeroInit in *. intros row col Hr Hc.
  specialize (PreH18 row col Hr Hc). destruct PreH18 as [Hz Hnone].
  split; intro Hf.
  - apply Hz. lia.
  - apply Hnone. lia.
Qed.

Lemma proof_of_max_words_entail_wit_19 : max_words_entail_wit_19.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_max_words_entail_wit_19_split_goal_1.
Qed.

Lemma proof_of_max_words_entail_wit_20_split_goal_1 : max_words_entail_wit_20_split_goal_1.
Proof. Abort.

Lemma proof_of_max_words_entail_wit_20 : max_words_entail_wit_20.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.mixed_full_Zlength input_dp (201*41)
    (replace_Znth (live_i*41+live_j) (Some 0) dp_cells)).
  Intros_p Hlen. rewrite Zlength_replace_Znth in Hlen.
  Exists ending_cells ending_values cnt_values (replace_Znth (live_i*41+live_j) (Some 0) dp_cells).
  assert (Hstep : DPZeroInit (replace_Znth (live_i*41+live_j) (Some 0) dp_cells)
    live_i (live_j+1)) by (apply zero_step__dp_initialization; auto; lia).
  split_pure_spatial.
  - cancel (IntArray.full input_text input_n text_l).
    cancel (IntArray.full input_words (201*input_s) words_l).
    cancel (IntArray.full input_lengths input_s lengths_l).
    cancel (IntArray.seg input_ending 0 input_n ending_values).
    cancel (IntArray.undef_seg input_ending input_n 200).
    cancel (IntArray.full input_cnt (201*201) cnt_values).
    cancel (IntArray.mixed_full input_dp (201*41)
      (replace_Znth (live_i*41+live_j) (Some 0) dp_cells)).
  - split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_max_words_entail_wit_21 : max_words_entail_wit_21.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength input_text input_n text_l). Intros_p Htext.
  prop_apply_p (IntArray.mixed_full_Zlength input_dp (201*41) dp_cells). Intros_p Hcells.
  assert (Hi : live_i = 201) by lia. subst live_i.
  assert (Hinit : dp_cells = map (@Some Z) (repeat 0 8241)).
  { apply initialized_cells__outer_dp_boundary; assumption. }
  rewrite Hinit.
  sep_apply_l_atomic (IntArray.mixed_full_to_full input_dp (201*41) (repeat 0 8241)).
  sep_apply_l_atomic (store_int_undef_store_int (&("i")) 201).
  pose proof (zero_table__outer_dp_boundary text_l words_l lengths_l input_n input_k
    Htext ltac:(lia) ltac:(lia)) as [Hdone [Hprefix Hfuture]].
  Exists ending_cells ending_values cnt_values (repeat 0 8241).
  split_pure_spatial; [entailer_with ltac:(lia || int_auto)|].
  split_pures; dump_pre_spatial; try assumption; try lia.
  - rewrite Zlength_correct, repeat_length. reflexivity.
  - intros. exact Hprefix.
Qed.

Lemma proof_of_max_words_entail_wit_23_split_goal_1 : max_words_entail_wit_23_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold DPBestPrefix. apply max_char__dp_candidates.
  split; [lia|]. split; [|auto].
  intros x [[Hone Hbad]|[Htwo [r [Hr Hvals]]]]; lia.
Qed.

Lemma proof_of_max_words_entail_wit_23 : max_words_entail_wit_23.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_max_words_entail_wit_23_split_goal_1.
Qed.

Lemma proof_of_max_words_entail_wit_24_1_split_goal_1 : max_words_entail_wit_24_1_split_goal_1.
Proof. Abort.

Lemma proof_of_max_words_entail_wit_24_1 : max_words_entail_wit_24_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength input_text input_n text_l).
  Intros_p Htextlen.
  pose proof (best_step__dp_candidates text_l words_l lengths_l ending_values
    dp_values cnt_values live_i live_p live_q live_best
    PreH16 PreH20 ltac:(lia) ltac:(lia) PreH22 PreH14 PreH24) as Hbest.
  rewrite Z.max_r in Hbest by lia.
  Exists ending_cells ending_values cnt_values dp_values.
  entailer_with ltac:(eauto; lia).
  apply store_int_undef_store_int.

Qed.

Lemma proof_of_max_words_entail_wit_24_2_split_goal_1 : max_words_entail_wit_24_2_split_goal_1.
Proof. Abort.

Lemma proof_of_max_words_entail_wit_24_2 : max_words_entail_wit_24_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength input_text input_n text_l).
  Intros_p Htextlen.
  pose proof (best_step__dp_candidates text_l words_l lengths_l ending_values
    dp_values cnt_values live_i live_p live_q live_best
    PreH16 PreH20 ltac:(lia) ltac:(lia) PreH22 PreH14 PreH24) as Hbest.
  rewrite Z.max_l in Hbest by lia.
  Exists ending_cells ending_values cnt_values dp_values.
  entailer_with ltac:(eauto; lia).
  apply store_int_undef_store_int.

Qed.

Lemma proof_of_max_words_entail_wit_25_1_split_goal_1 : max_words_entail_wit_25_1_split_goal_1.
Proof. Abort.

Lemma proof_of_max_words_entail_wit_25_1_split_goal_2 : max_words_entail_wit_25_1_split_goal_2.
Proof. Abort.

Lemma proof_of_max_words_entail_wit_25_1_split_goal_3 : max_words_entail_wit_25_1_split_goal_3.
Proof. Abort.

Lemma proof_of_max_words_entail_wit_25_1 : max_words_entail_wit_25_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength input_text input_n text_l).
  Intros_p Htext.
  subst live_p.
  prop_apply_p (IntArray.full_Zlength input_dp (201*41)
    (replace_Znth (live_i*41+1) (Znth (0*201+live_i-1) cnt_values 0) dp_values)).
  Intros_p Hupdated_length.
  assert (Hcount : IntervalCount text_l words_l lengths_l ending_values 0 (live_i-1)
    (Znth (0*201+live_i-1) cnt_values 0)).
  { apply PreH14; rewrite ?Htext; lia. }
  assert (Hvalue : ExactSegmentsValue text_l words_l lengths_l live_i 1
    (Znth (0*201+live_i-1) cnt_values 0)).
  { eapply partition_one_value__dp_commit; eauto. rewrite Htext. lia. }
  assert (Hfront : DPTablePrefix text_l words_l lengths_l
    (replace_Znth (live_i*41+1) (Znth (0*201+live_i-1) cnt_values 0) dp_values) 1 (live_i+1)).
  { eapply table_update_prefix__dp_commit with (n:=input_n); eauto; lia. }
  assert (Hfuture : DPTableFutureZero
    (replace_Znth (live_i*41+1) (Znth (0*201+live_i-1) cnt_values 0) dp_values) input_n input_k 1).
  { eapply table_update_future__dp_commit; eauto; lia. }
  Exists ending_cells ending_values cnt_values (replace_Znth (live_i*41+1) (Znth (0*201+live_i-1) cnt_values 0) dp_values).
  split_pure_spatial.
  - sep_apply (store_int_undef_store_int (&("best")) (Znth (0*201+live_i-1) cnt_values 0)).
    cancel.
  - split_pures; dump_pre_spatial; assumption || lia.
Qed.

Lemma proof_of_max_words_entail_wit_25_2_split_goal_1 : max_words_entail_wit_25_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply table_update_future__dp_commit; eauto; lia.
Qed.

Lemma proof_of_max_words_entail_wit_25_2_split_goal_2 : max_words_entail_wit_25_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hqi : live_q=live_i) by lia. subst live_q.
  assert (Htext : Zlength text_l<=input_n).
  { eapply earliest_text_upper__dp_commit; eauto; lia. }
  assert (Hvalue : ExactSegmentsValue text_l words_l lengths_l live_i live_p live_best).
  { eapply partition_recurrence_general__dp_commit; eauto; lia. }
  eapply table_update_prefix_general__dp_commit with (n:=input_n); eauto; lia.
Qed.

Lemma proof_of_max_words_entail_wit_25_2_split_goal_3 : max_words_entail_wit_25_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth. exact PreH14.
Qed.

Lemma proof_of_max_words_entail_wit_25_2 : max_words_entail_wit_25_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_max_words_entail_wit_25_2_split_goal_1.
  - Goal_apply proof_of_max_words_entail_wit_25_2_split_goal_2.
  - Goal_apply proof_of_max_words_entail_wit_25_2_split_goal_3.
Qed.

Lemma proof_of_max_words_entail_wit_26_split_goal_1 : max_words_entail_wit_26_split_goal_1.
Proof. Abort.

Lemma proof_of_max_words_entail_wit_26_split_goal_2 : max_words_entail_wit_26_split_goal_2.
Proof. Abort.

Lemma proof_of_max_words_entail_wit_26_split_goal_3 : max_words_entail_wit_26_split_goal_3.
Proof. Abort.

Lemma proof_of_max_words_entail_wit_26 : max_words_entail_wit_26.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength input_text input_n text_l). Intros_p Htext.
  assert (Hi : live_i = input_n + 1) by lia.
  rewrite Hi in PreH19.
  pose proof (complete_column__outer_dp_boundary text_l words_l lengths_l dp_values
    input_n input_k live_p Htext ltac:(lia) PreH8 PreH19 PreH20) as [Hdone Hprefix].
  assert (Hfuture : DPTableFutureZero dp_values input_n input_k (live_p+1)).
  { intros i j Hi' Hj. apply PreH20; lia. }
  sep_apply_l_atomic (store_int_undef_store_int (&("i")) live_i).
  Exists ending_cells ending_values cnt_values dp_values.
  split_pure_spatial; [entailer_with ltac:(lia || int_auto)|].
  split_pures; dump_pre_spatial; try assumption; lia.
Qed.

Lemma proof_of_max_words_return_wit_1 : max_words_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists (map (@Some Z) ending_values ++ repeat None (Z.to_nat (200-input_n))) ending_values (map (@Some Z) cnt_values) cnt_values (map (@Some Z) dp_values) dp_values.
  split_pure_spatial.
  - sep_apply_l_atomic (IntArray.full_to_mixed_full input_dp (201*41) dp_values).
    sep_apply_l_atomic (IntArray.full_to_mixed_full input_cnt (201*201) cnt_values).
    sep_apply_l_atomic (IntArray.seg_to_mixed_seg input_ending 0 input_n ending_values).
    sep_apply_l_atomic (IntArray.undef_seg_to_mixed_seg input_ending input_n 200).
    sep_apply_l_atomic (IntArray.mixed_seg_merge_to_mixed_full input_ending 0 input_n 200
      (map (@Some Z) ending_values) (repeat None (Z.to_nat (200-input_n))) ltac:(lia)).
    replace (input_ending + 0 * sizeof(INT)) with input_ending by (simpl; lia).
    replace (200-0) with 200 by lia.
    cancel (IntArray.full input_text input_n text_l).
    cancel (IntArray.full input_words (201*input_s) words_l).
    cancel (IntArray.full input_lengths input_s lengths_l).
    cancel (IntArray.mixed_full input_dp (201*41) (map (@Some Z) dp_values)).
    cancel (IntArray.mixed_full input_cnt (201*201) (map (@Some Z) cnt_values)).
    cancel (IntArray.mixed_full input_ending 200
      (map (@Some Z) ending_values ++ repeat None (Z.to_nat (200-input_n)))).
  - split_pures; dump_pre_spatial.
    + unfold MaximumWordCount. apply (proj1 (PreH17 input_n input_k ltac:(lia) ltac:(lia))). lia.
    + assumption.
    + assumption.
    + apply prefix_padding__final_result; lia.
    + assumption.
    + apply table_map__final_result.
    + assumption.
    + apply dp_map__final_result; lia.
Qed.

