From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Engineering.string Require Import strcat_goal.
From SimpleC.EE.LLM_bench.Engineering.string Require Import strcat_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Local Open Scope sac.

Lemma proof_of_strcat_safety_wit_3_split_goal_1 : strcat_safety_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: unfold string_length in *.
  all: pose proof (Zlength_nonneg src_str); lia.
Qed.

Lemma proof_of_strcat_safety_wit_3_split_goal_2 : strcat_safety_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial; unfold INT_MIN; lia.
Qed.

Lemma proof_of_strcat_safety_wit_3 : strcat_safety_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_strcat_safety_wit_3_split_goal_1.
  - Goal_apply proof_of_strcat_safety_wit_3_split_goal_2.
Qed.

Lemma proof_of_strcat_safety_wit_8_split_goal_1 : strcat_safety_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: unfold string_length in *.
  all: pose proof (Zlength_nonneg dst_str); lia.
Qed.

Lemma proof_of_strcat_safety_wit_8_split_goal_2 : strcat_safety_wit_8_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial; unfold INT_MIN; lia.
Qed.

Lemma proof_of_strcat_safety_wit_8 : strcat_safety_wit_8.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_strcat_safety_wit_8_split_goal_1.
  - Goal_apply proof_of_strcat_safety_wit_8_split_goal_2.
Qed.

Lemma proof_of_strcat_entail_wit_1_split_goal_1 : strcat_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: intros; lia.
Qed.

Lemma proof_of_strcat_entail_wit_1_split_goal_2 : strcat_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold string_length; apply Zlength_nonneg.
Qed.

Lemma proof_of_strcat_entail_wit_1 : strcat_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_strcat_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_strcat_entail_wit_1_split_goal_2.
Qed.

Lemma proof_of_strcat_entail_wit_2_split_goal_1 : strcat_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold string_length, c_string in *.
  assert (Hi : i < Zlength dst_str) by
    (eapply helper_c_string_nonzero_lt; eauto).
  destruct (Z_lt_ge_dec k i) as [Hki | Hki].
  - match goal with H : forall k : Z, _ |- _ => apply H; lia end.
  - assert (k = i) by lia; subst k.
    match goal with H : Znth i (dst_str ++ 0 :: nil) 0 <> 0 |- _ =>
      rewrite app_Znth1 in H by lia; exact H
    end.
Qed.

Lemma proof_of_strcat_entail_wit_2_split_goal_2 : strcat_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold string_length, c_string in *.
  assert (Hi : i < Zlength dst_str) by
    (eapply helper_c_string_nonzero_lt; eauto).
  lia.
Qed.

Lemma proof_of_strcat_entail_wit_2 : strcat_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_strcat_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_strcat_entail_wit_2_split_goal_2.
Qed.

Lemma proof_of_strcat_entail_wit_3_split_goal_1 : strcat_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial. unfold string_length. apply Zlength_nonneg.
Qed.

Lemma proof_of_strcat_entail_wit_3_split_goal_2 : strcat_entail_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial. eapply helper_c_string_zero_index; eauto; lia.
Qed.

Lemma proof_of_strcat_entail_wit_3_split_goal_3 : strcat_entail_wit_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial. unfold string_length, c_string.
  rewrite Z.add_0_r, app_Znth2 by lia.
  replace (Zlength dst_str - Zlength dst_str) with 0 by lia.
  reflexivity.
Qed.

Lemma proof_of_strcat_entail_wit_3_split_goal_spatial : strcat_entail_wit_3_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.add_0_r, Zsublist_nil by lia. rewrite app_nil_r.
  unfold c_string.
  pose proof (CharArray.missing_i_to_seg_tail dest 0 (string_length dst_str + 1) 0 dst_str) as Htail.
  replace (string_length dst_str + 1 - 1) with (string_length dst_str) in Htail by lia.
  sep_apply Htail.
  sep_apply (CharArray.seg_to_full dest 0 (string_length dst_str) dst_str).
  replace (dest + 0 * sizeof (CHAR)) with dest by lia.
  rewrite Z.sub_0_r. cancel.
Qed.

Lemma proof_of_strcat_entail_wit_3 : strcat_entail_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_strcat_entail_wit_3_split_goal_spatial dst_str src_str dest i).
  - Goal_apply (proof_of_strcat_entail_wit_3_split_goal_1 dst_str src_str dest i).
  - Goal_apply (proof_of_strcat_entail_wit_3_split_goal_2 dst_str src_str dest i).
  - Goal_apply (proof_of_strcat_entail_wit_3_split_goal_3 dst_str src_str dest i).
Qed.

Lemma proof_of_strcat_entail_wit_4_split_goal_1 : strcat_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold string_length, c_string in *.
  eapply helper_c_string_nonzero_lt; eauto.
Qed.

Lemma proof_of_strcat_entail_wit_4 : strcat_entail_wit_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_strcat_entail_wit_4_split_goal_1.
Qed.

Lemma proof_of_strcat_entail_wit_5_split_goal_spatial : strcat_entail_wit_5_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold string_length, c_string in *.
  rewrite app_Znth1 by lia.
  replace ((dst_str ++ sublist 0 j src_str) ++ (Znth j src_str 0 :: nil))
    with (dst_str ++ sublist 0 (j + 1) src_str) by
    (rewrite helper_sublist_snoc_Z with (d := 0) by lia; apply app_assoc).
  replace (Zlength dst_str + j + 1 + 1) with (Zlength dst_str + (j + 1) + 1) by lia.
  set (l := dst_str ++ sublist 0 (j + 1) src_str).
  assert (Hlen : Zlength l = Zlength dst_str + (j + 1)) by
    (unfold l; rewrite Zlength_app, Zlength_sublist0 by lia; reflexivity).
  rewrite <- Hlen.
  sep_apply (CharArray.full_split_to_full dest (Zlength l) (Zlength l + 1) (l ++ 0 :: nil));
    try (pose proof (Zlength_nonneg l); lia).
  rewrite sublist_split_app_l by lia.
  rewrite sublist_self by reflexivity.
  rewrite helper_sublist_app_last_Z.
  replace (Zlength l + 1 - Zlength l) with 1 by lia.
  sep_apply (helper_chararray_full_single_point (dest + Zlength l * sizeof (CHAR)) 0).
  cancel.
Qed.

Lemma proof_of_strcat_entail_wit_5 : strcat_entail_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_strcat_entail_wit_5_split_goal_spatial dst_str src_str dest i j).
Qed.

Lemma proof_of_strcat_return_wit_1_split_goal_spatial : strcat_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hj : j = string_length src_str) by
    (eapply helper_c_string_zero_index; eauto; lia).
  subst j.
  unfold string_length in *.
  rewrite sublist_self by reflexivity.
  rewrite CharArray.undef_seg_empty.
  sep_apply (helper_chararray_full_snoc dest (Zlength dst_str + Zlength src_str) (dst_str ++ src_str) 0 ltac:(pose proof (Zlength_nonneg dst_str); pose proof (Zlength_nonneg src_str); lia)).
  unfold c_string. rewrite Zlength_app. cancel.
Qed.

Lemma proof_of_strcat_return_wit_1 : strcat_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_strcat_return_wit_1_split_goal_spatial.
Qed.

Lemma proof_of_strncat_entail_wit_1_split_goal_1 : strncat_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: intros; lia.
Qed.

Lemma proof_of_strncat_entail_wit_1_split_goal_2 : strncat_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold string_length; apply Zlength_nonneg.
Qed.

Lemma proof_of_strncat_entail_wit_1 : strncat_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_strncat_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_strncat_entail_wit_1_split_goal_2.
Qed.

Lemma proof_of_strncat_entail_wit_2_split_goal_1 : strncat_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold string_length, c_string in *.
  assert (Hi : i < Zlength dst_str) by
    (eapply helper_c_string_nonzero_lt; eauto).
  destruct (Z_lt_ge_dec k i) as [Hki | Hki].
  - match goal with H : forall k : Z, _ |- _ => apply H; lia end.
  - assert (k = i) by lia; subst k.
    match goal with H : Znth i (dst_str ++ 0 :: nil) 0 <> 0 |- _ =>
      rewrite app_Znth1 in H by lia; exact H
    end.
Qed.

Lemma proof_of_strncat_entail_wit_2_split_goal_2 : strncat_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold string_length, c_string in *.
  assert (Hi : i < Zlength dst_str) by
    (eapply helper_c_string_nonzero_lt; eauto).
  lia.
Qed.

Lemma proof_of_strncat_entail_wit_2 : strncat_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_strncat_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_strncat_entail_wit_2_split_goal_2.
Qed.

Lemma proof_of_strncat_entail_wit_3_split_goal_1 : strncat_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial. unfold string_length. apply Zlength_nonneg.
Qed.

Lemma proof_of_strncat_entail_wit_3_split_goal_2 : strncat_entail_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial. eapply helper_c_string_zero_index; eauto; lia.
Qed.

Lemma proof_of_strncat_entail_wit_3_split_goal_3 : strncat_entail_wit_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial. unfold string_length, c_string.
  rewrite Z.add_0_r, app_Znth2 by lia.
  replace (Zlength dst_str - Zlength dst_str) with 0 by lia.
  reflexivity.
Qed.

Lemma proof_of_strncat_entail_wit_3_split_goal_spatial : strncat_entail_wit_3_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.add_0_r, Zsublist_nil by lia. rewrite app_nil_r.
  unfold c_string.
  pose proof (CharArray.missing_i_to_seg_tail dest 0 (string_length dst_str + 1) 0 dst_str) as Htail.
  replace (string_length dst_str + 1 - 1) with (string_length dst_str) in Htail by lia.
  sep_apply Htail.
  sep_apply (CharArray.seg_to_full dest 0 (string_length dst_str) dst_str).
  replace (dest + 0 * sizeof (CHAR)) with dest by lia.
  rewrite Z.sub_0_r. cancel.
Qed.

Lemma proof_of_strncat_entail_wit_3 : strncat_entail_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_strncat_entail_wit_3_split_goal_spatial dst_str src_str dest n i).
  - Goal_apply (proof_of_strncat_entail_wit_3_split_goal_1 dst_str src_str dest n i).
  - Goal_apply (proof_of_strncat_entail_wit_3_split_goal_2 dst_str src_str dest n i).
  - Goal_apply (proof_of_strncat_entail_wit_3_split_goal_3 dst_str src_str dest n i).
Qed.

Lemma proof_of_strncat_entail_wit_4_split_goal_1 : strncat_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial. unfold string_length, c_string in *.
  pose proof (helper_c_string_nonzero_lt src_str j ltac:(lia) ltac:(lia) ltac:(assumption)). lia.
Qed.

Lemma proof_of_strncat_entail_wit_4_split_goal_spatial : strncat_entail_wit_4_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold string_length, c_string in *.
  assert (Hlt : j < Zlength src_str) by
    (eapply helper_c_string_nonzero_lt; eauto).
  rewrite app_Znth1 by lia.
  replace ((dst_str ++ sublist 0 j src_str) ++ (Znth j src_str 0 :: nil))
    with (dst_str ++ sublist 0 (j + 1) src_str) by
    (rewrite helper_sublist_snoc_Z with (d := 0) by lia; apply app_assoc).
  replace (Zlength dst_str + j + 1 + 1) with (Zlength dst_str + (j + 1) + 1) by lia.
  set (l := dst_str ++ sublist 0 (j + 1) src_str).
  assert (Hlen : Zlength l = Zlength dst_str + (j + 1)) by
    (unfold l; rewrite Zlength_app, Zlength_sublist0 by lia; reflexivity).
  rewrite <- Hlen.
  sep_apply (CharArray.full_split_to_full dest (Zlength l) (Zlength l + 1) (l ++ 0 :: nil));
    try (pose proof (Zlength_nonneg l); lia).
  rewrite sublist_split_app_l by lia.
  rewrite sublist_self by reflexivity.
  rewrite helper_sublist_app_last_Z.
  replace (Zlength l + 1 - Zlength l) with 1 by lia.
  sep_apply (helper_chararray_full_single_point (dest + Zlength l * sizeof (CHAR)) 0).
  cancel.
Qed.

Lemma proof_of_strncat_entail_wit_4 : strncat_entail_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_strncat_entail_wit_4_split_goal_spatial dst_str src_str dest n i j).
  - Goal_apply (proof_of_strncat_entail_wit_4_split_goal_1 dst_str src_str dest n i j).
Qed.

Lemma proof_of_strncat_return_wit_1 : strncat_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hj : j = n) by lia. subst j.
  Exists (dst_str ++ sublist 0 n src_str).
  assert (Hlen : string_length (dst_str ++ sublist 0 n src_str) = string_length dst_str + n).
  { unfold string_length in *. rewrite Zlength_app, Zlength_sublist0 by lia. lia. }
  split_pure_spatial.
  - unfold store_string. rewrite Hlen.
    sep_apply (helper_chararray_full_snoc dest (string_length dst_str + n) (dst_str ++ sublist 0 n src_str) 0 ltac:(unfold string_length; pose proof (Zlength_nonneg dst_str); lia)).
    unfold c_string. cancel.
  - split_pures; dump_pre_spatial; try reflexivity.
    unfold strncat_result. split; [lia|].
    destruct (Z.eq_dec n (string_length src_str)) as [Heq|Hneq].
    + left. split; [lia|]. subst n. unfold string_length. rewrite sublist_self by reflexivity. reflexivity.
    + right. split; [lia|reflexivity].
Qed.

Lemma proof_of_strncat_return_wit_2 : strncat_return_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hj : j = string_length src_str) by
    (eapply helper_c_string_zero_index; eauto; lia).
  subst j.
  Exists (dst_str ++ src_str).
  split_pure_spatial.
  - unfold store_string, string_length in *.
    rewrite sublist_self, Zlength_app by reflexivity.
    sep_apply (helper_chararray_full_snoc dest (Zlength dst_str + Zlength src_str) (dst_str ++ src_str) 0 ltac:(pose proof (Zlength_nonneg dst_str); pose proof (Zlength_nonneg src_str); lia)).
    unfold c_string. cancel.
  - split_pures; dump_pre_spatial; try reflexivity.
    unfold strncat_result. split; [lia|]. left. split; [lia|reflexivity].
Qed.

