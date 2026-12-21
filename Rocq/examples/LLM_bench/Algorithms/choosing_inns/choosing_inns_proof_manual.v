Require Import SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.
#[local] Existing Instance choosing_inns_c_program.ProgramCEnv | 0.
From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Algorithms.choosing_inns Require Import choosing_inns_goal.
From SimpleC.EE.LLM_bench.Algorithms.choosing_inns Require Import choosing_inns_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_lib.
Local Open Scope sac.

Lemma proof_of_initCounts_entail_wit_1_split_goal_1 : initCounts_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: constructor.
Qed.

Lemma proof_of_initCounts_entail_wit_1_split_goal_2 : initCounts_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: reflexivity.
Qed.

Lemma proof_of_initCounts_entail_wit_1_split_goal_3 : initCounts_entail_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: constructor.
Qed.

Lemma proof_of_initCounts_entail_wit_1_split_goal_4 : initCounts_entail_wit_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: reflexivity.
Qed.

Lemma proof_of_initCounts_entail_wit_1 : initCounts_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_initCounts_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_initCounts_entail_wit_1_split_goal_2.
  - Goal_apply proof_of_initCounts_entail_wit_1_split_goal_3.
  - Goal_apply proof_of_initCounts_entail_wit_1_split_goal_4.
Qed.

Lemma proof_of_initCounts_entail_wit_2_split_goal_1 : initCounts_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply Forall_app; split; [assumption | repeat constructor].
Qed.

Lemma proof_of_initCounts_entail_wit_2_split_goal_2 : initCounts_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
Qed.

Lemma proof_of_initCounts_entail_wit_2_split_goal_3 : initCounts_entail_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply Forall_app; split; [assumption | repeat constructor].
Qed.

Lemma proof_of_initCounts_entail_wit_2_split_goal_4 : initCounts_entail_wit_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
Qed.

Lemma proof_of_initCounts_entail_wit_2 : initCounts_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_initCounts_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_initCounts_entail_wit_2_split_goal_2.
  - Goal_apply proof_of_initCounts_entail_wit_2_split_goal_3.
  - Goal_apply proof_of_initCounts_entail_wit_2_split_goal_4.
Qed.

Lemma proof_of_copyCounts_entail_wit_1_split_goal_1 : copyCounts_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply CopyCountsPrefix_zero; assumption.
Qed.

Lemma proof_of_copyCounts_entail_wit_1 : copyCounts_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_copyCounts_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_copyCounts_entail_wit_2_split_goal_1 : copyCounts_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply CopyCountsPrefix_step_replace; try assumption; lia.
Qed.

Lemma proof_of_copyCounts_entail_wit_2_split_goal_2 : copyCounts_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply (proj2 (AUXLib.MonotonicList.Forall_Znth _ 0 _)). intros idx Hidx.
  rewrite Zlength_replace_Znth in Hidx.
  destruct (Z.eq_dec idx i) as [Heq | Hneq].
  - subst idx. rewrite Znth_replace_Znth_Same by lia.
    apply (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 seen_l) PreH8). lia.
  - rewrite Znth_replace_Znth_Diff by lia.
    apply (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 good_cur) PreH14). exact Hidx.
Qed.

Lemma proof_of_copyCounts_entail_wit_2_split_goal_3 : copyCounts_entail_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply (proj2 (AUXLib.MonotonicList.Forall_Znth _ 0 _)). intros idx Hidx.
  rewrite Zlength_replace_Znth in Hidx.
  destruct (Z.eq_dec idx i) as [Heq | Hneq].
  - subst idx. rewrite Znth_replace_Znth_Same by lia.
    apply (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 seen_l) PreH7). lia.
  - rewrite Znth_replace_Znth_Diff by lia.
    apply (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 good_cur) PreH13). exact Hidx.
Qed.

Lemma proof_of_copyCounts_entail_wit_2_split_goal_4 : copyCounts_entail_wit_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth. assumption.
Qed.

Lemma proof_of_copyCounts_entail_wit_2 : copyCounts_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_copyCounts_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_copyCounts_entail_wit_2_split_goal_2.
  - Goal_apply proof_of_copyCounts_entail_wit_2_split_goal_3.
  - Goal_apply proof_of_copyCounts_entail_wit_2_split_goal_4.
Qed.

Lemma proof_of_copyCounts_return_wit_1_split_goal_1 : copyCounts_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply CopyCountsPrefix_full_eq; eauto.
Qed.

Lemma proof_of_copyCounts_return_wit_1 : copyCounts_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_copyCounts_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_countChoosingInns_entail_wit_1_split_goal_spatial : countChoosingInns_entail_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite !Z.mul_0_l, !Z.add_0_r.
  sep_apply (IntArray.undef_full_split_to_undef_seg (&( "seen" )) k 50 ltac:(lia)).
  sep_apply (IntArray.undef_full_split_to_undef_seg (&( "good" )) k 50 ltac:(lia)).
  sep_apply (IntArray.undef_seg_to_undef_full (&( "seen" )) 0 k).
  sep_apply (IntArray.undef_seg_to_undef_full (&( "good" )) 0 k).
  rewrite !Z.mul_0_l, !Z.add_0_r, !Z.sub_0_r.
  cancel.
Qed.

Lemma proof_of_countChoosingInns_entail_wit_1 : countChoosingInns_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_countChoosingInns_entail_wit_1_split_goal_spatial.
Qed.

Lemma proof_of_countChoosingInns_entail_wit_2 : countChoosingInns_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists seen_l good_l.
  rewrite !Z.mul_0_l, !Z.add_0_r.
  split_pure_spatial.
  - cancel (IntArray.full colors n colors_l).
    cancel (IntArray.full costs n costs_l).
    cancel (IntArray.full (&( "seen" )) k seen_l).
    cancel (IntArray.full (&( "good" )) k good_l).
    cancel (IntArray.undef_seg (&( "seen" )) k 50).
    cancel (IntArray.undef_seg (&( "good" )) k 50).
  -
  split_pures; dump_pre_spatial; try assumption; try lia.
  all: try (eapply Forall_impl; [| eassumption]; intros value Hvalue; subst value; lia).
  subst answer.
  apply CountsZeroFull_to_ChoosingPrefixState_zero; split; assumption.
Qed.

Lemma proof_of_countChoosingInns_entail_wit_3_split_goal_1 : countChoosingInns_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 colors_l) PreH10 i ltac:(lia)) as Hcolorlo.
  pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 colors_l) PreH11 i ltac:(lia)) as Hcolorhi.

  pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 seen_l) PreH23 (Znth i colors_l 0) ltac:(lia)) as Hvalue.
  lia.
Qed.

Lemma proof_of_countChoosingInns_entail_wit_3_split_goal_2 : countChoosingInns_entail_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 colors_l) PreH10 i ltac:(lia)) as Hcolorlo.
  pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 colors_l) PreH11 i ltac:(lia)) as Hcolorhi.
  pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 good_l) PreH26 (Znth i colors_l 0) ltac:(lia)) as Hvalue.
  lia.
Qed.

Lemma proof_of_countChoosingInns_entail_wit_3_split_goal_3 : countChoosingInns_entail_wit_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 colors_l) PreH10 i ltac:(lia)) as Hcolorlo.
  pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 colors_l) PreH11 i ltac:(lia)) as Hcolorhi.

  pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 seen_l) PreH23 (Znth i colors_l 0) ltac:(lia)) as Hvalue.
  lia.
Qed.

Lemma proof_of_countChoosingInns_entail_wit_3_split_goal_4 : countChoosingInns_entail_wit_3_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 colors_l) PreH10 i ltac:(lia)) as Hcolorlo.
  pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 colors_l) PreH11 i ltac:(lia)) as Hcolorhi.
  pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 good_l) PreH26 (Znth i colors_l 0) ltac:(lia)) as Hvalue.
  lia.
Qed.

Lemma proof_of_countChoosingInns_entail_wit_3_split_goal_5 : countChoosingInns_entail_wit_3_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 colors_l) PreH10 i ltac:(lia)) as Hcolorlo.
  pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 colors_l) PreH11 i ltac:(lia)) as Hcolorhi.
  pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 good_l) PreH25 (Znth i colors_l 0) ltac:(lia)) as Hvalue.
  lia.
Qed.

Lemma proof_of_countChoosingInns_entail_wit_3_split_goal_6 : countChoosingInns_entail_wit_3_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 colors_l) PreH10 i ltac:(lia)) as Hcolorlo.
  pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 colors_l) PreH11 i ltac:(lia)) as Hcolorhi.

  pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 seen_l) PreH23 (Znth i colors_l 0) ltac:(lia)) as Hvalue.
  lia.
Qed.

Lemma proof_of_countChoosingInns_entail_wit_3_split_goal_7 : countChoosingInns_entail_wit_3_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 colors_l) PreH10 i ltac:(lia)) as Hcolorlo.
  pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 colors_l) PreH11 i ltac:(lia)) as Hcolorhi.
  pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 seen_l) PreH22 (Znth i colors_l 0) ltac:(lia)) as Hvalue.
  lia.
Qed.

Lemma proof_of_countChoosingInns_entail_wit_3_split_goal_8 : countChoosingInns_entail_wit_3_split_goal_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 costs_l) PreH13 i ltac:(lia)) as Hvalue.
  lia.
Qed.

Lemma proof_of_countChoosingInns_entail_wit_3_split_goal_9 : countChoosingInns_entail_wit_3_split_goal_9.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 costs_l) PreH12 i ltac:(lia)) as Hvalue.
  lia.
Qed.

Lemma proof_of_countChoosingInns_entail_wit_3_split_goal_10 : countChoosingInns_entail_wit_3_split_goal_10.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 colors_l) PreH11 i ltac:(lia)) as Hvalue.
  lia.
Qed.

Lemma proof_of_countChoosingInns_entail_wit_3_split_goal_11 : countChoosingInns_entail_wit_3_split_goal_11.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 colors_l) PreH10 i ltac:(lia)) as Hvalue.
  lia.
Qed.

Lemma proof_of_countChoosingInns_entail_wit_3 : countChoosingInns_entail_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_countChoosingInns_entail_wit_3_split_goal_1.
  - Goal_apply proof_of_countChoosingInns_entail_wit_3_split_goal_2.
  - Goal_apply proof_of_countChoosingInns_entail_wit_3_split_goal_3.
  - Goal_apply proof_of_countChoosingInns_entail_wit_3_split_goal_4.
  - Goal_apply proof_of_countChoosingInns_entail_wit_3_split_goal_5.
  - Goal_apply proof_of_countChoosingInns_entail_wit_3_split_goal_6.
  - Goal_apply proof_of_countChoosingInns_entail_wit_3_split_goal_7.
  - Goal_apply proof_of_countChoosingInns_entail_wit_3_split_goal_8.
  - Goal_apply proof_of_countChoosingInns_entail_wit_3_split_goal_9.
  - Goal_apply proof_of_countChoosingInns_entail_wit_3_split_goal_10.
  - Goal_apply proof_of_countChoosingInns_entail_wit_3_split_goal_11.
Qed.

Lemma proof_of_countChoosingInns_entail_wit_4 : countChoosingInns_entail_wit_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hseen : Zlength seen_l = k /\ Forall (fun v : Z => 0 <= v <= i) seen_l).
  { split; [assumption |]. rewrite Forall_forall in PreH35, PreH36 |- *.
    intros v Hv; specialize (PreH35 v Hv); specialize (PreH36 v Hv); lia. }
  assert (Hgood : Zlength good_l = k /\ Forall (fun v : Z => 0 <= v <= i) good_l).
  { split; [assumption |]. rewrite Forall_forall in PreH38, PreH39 |- *.
    intros v Hv; specialize (PreH38 v Hv); specialize (PreH39 v Hv); lia. }
  assert (Hsafe : 0 <= i <= Zlength colors_l /\ Zlength costs_l = Zlength colors_l /\
    (Zlength seen_l = k /\ Forall (fun v : Z => 0 <= v <= i) seen_l) /\
    (Zlength good_l = k /\ Forall (fun v : Z => 0 <= v <= i) good_l)).
  { repeat split; try lia; tauto. }
  pose proof (ChoosingPrefixDataSafe_step_expensive colors_l costs_l i k seen_l good_l c
    Hsafe ltac:(lia) ltac:(lia)) as Hsafe_next.
  pose proof (CountArraySafe_increment_at seen_l k i c Hseen ltac:(lia)) as [Hnext_len Hnext_bounds].
  Exists (replace_Znth c (Znth c seen_l 0 + 1) seen_l) seen_l good_l.
  pose proof (ChoosingPrefixState_step_affordable_after_copy colors_l costs_l i k p answer
    (answer + Znth c seen_l 0) seen_l good_l
    (replace_Znth c (Znth c seen_l 0 + 1) seen_l) c
    Hsafe PreH40 ltac:(lia) ltac:(lia) PreH2 ltac:(lia) eq_refl eq_refl) as Hstate_next.
  pose proof (ChoosingPrefixDataSafe_step_affordable_after_copy colors_l costs_l i k seen_l good_l c
    Hsafe ltac:(lia) ltac:(lia)) as Hsafe_copy.
  pose proof (ChoosingPrefixState_answer_bound colors_l costs_l (i+1) k p
    (answer + Znth c seen_l 0) _ _ n Hsafe_copy Hstate_next ltac:(lia) PreH5) as Hanswer.
  rewrite !Z.mul_0_l, !Z.add_0_r.
  split_pure_spatial.
  - cancel (IntArray.full colors n colors_l).
    cancel (IntArray.full costs n costs_l).
    cancel (IntArray.undef_seg (&("seen")) k 50).
    cancel (IntArray.undef_seg (&("good")) k 50).
    cancel.
  - split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia.
    all: try (replace (answer + Znth c seen_l 0 - Znth c seen_l 0) with answer by lia; exact PreH40).
    all: first [eapply Forall_impl; [| exact Hnext_bounds] | eapply Forall_impl; [| exact (proj2 Hgood)]];
      intros v Hv; cbn in Hv |- *; lia.
Qed.

Lemma proof_of_countChoosingInns_entail_wit_5 : countChoosingInns_entail_wit_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hseen : Zlength seen_l = k /\ Forall (fun v : Z => 0 <= v <= i) seen_l).
  { split; [assumption |]. rewrite Forall_forall in PreH28, PreH29 |- *.
    intros v Hv; specialize (PreH28 v Hv); specialize (PreH29 v Hv); lia. }
  assert (Hgood : Zlength good_l = k /\ Forall (fun v : Z => 0 <= v <= i) good_l).
  { split; [assumption |]. rewrite Forall_forall in PreH31, PreH32 |- *.
    intros v Hv; specialize (PreH31 v Hv); specialize (PreH32 v Hv); lia. }
  assert (Hsafe : 0 <= i <= Zlength colors_l /\ Zlength costs_l = Zlength colors_l /\
    (Zlength seen_l = k /\ Forall (fun v : Z => 0 <= v <= i) seen_l) /\
    (Zlength good_l = k /\ Forall (fun v : Z => 0 <= v <= i) good_l)).
  { repeat split; try lia; tauto. }
  pose proof (ChoosingPrefixState_step_affordable_after_copy colors_l costs_l i k p
    (answer - Znth c seen_l 0) answer seen_l good_l seen_next c
    Hsafe PreH42 ltac:(lia) ltac:(lia) PreH1 ltac:(lia) ltac:(lia) PreH23) as Hstate_next.
  Exists seen_next.
  rewrite !Z.mul_0_l, !Z.add_0_r.
  split_pure_spatial.
  - cancel (IntArray.full colors n colors_l).
    cancel (IntArray.full costs n costs_l).
    cancel (IntArray.undef_seg (&("seen")) k 50).
    cancel (IntArray.undef_seg (&("good")) k 50).
    cancel.
  - split_pures; dump_pre_spatial; assumption || lia.
Qed.

Lemma proof_of_countChoosingInns_entail_wit_6 : countChoosingInns_entail_wit_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hseen : Zlength seen_l = k /\ Forall (fun v : Z => 0 <= v <= i) seen_l).
  { split; [assumption |]. rewrite Forall_forall in PreH35, PreH36 |- *.
    intros v Hv; specialize (PreH35 v Hv); specialize (PreH36 v Hv); lia. }
  assert (Hgood : Zlength good_l = k /\ Forall (fun v : Z => 0 <= v <= i) good_l).
  { split; [assumption |]. rewrite Forall_forall in PreH38, PreH39 |- *.
    intros v Hv; specialize (PreH38 v Hv); specialize (PreH39 v Hv); lia. }
  assert (Hsafe : 0 <= i <= Zlength colors_l /\ Zlength costs_l = Zlength colors_l /\
    (Zlength seen_l = k /\ Forall (fun v : Z => 0 <= v <= i) seen_l) /\
    (Zlength good_l = k /\ Forall (fun v : Z => 0 <= v <= i) good_l)).
  { repeat split; try lia; tauto. }
  pose proof (ChoosingPrefixDataSafe_step_expensive colors_l costs_l i k seen_l good_l c
    Hsafe ltac:(lia) ltac:(lia)) as Hsafe_next.
  pose proof (CountArraySafe_increment_at seen_l k i c Hseen ltac:(lia)) as [Hnext_len Hnext_bounds].
  Exists (replace_Znth c (Znth c seen_l 0 + 1) seen_l) seen_l good_l.
  pose proof (ChoosingPrefixState_step_expensive colors_l costs_l i k p answer
    (answer + Znth c good_l 0) seen_l good_l
    (replace_Znth c (Znth c seen_l 0 + 1) seen_l) c
    Hsafe PreH40 ltac:(lia) ltac:(lia) PreH2 ltac:(lia) eq_refl eq_refl) as Hstate_next.
  pose proof (ChoosingPrefixState_answer_bound colors_l costs_l (i+1) k p
    (answer + Znth c good_l 0) _ _ n Hsafe_next Hstate_next ltac:(lia) PreH5) as Hanswer.
  split_pure_spatial.
  - cancel (IntArray.full colors n colors_l).
    cancel (IntArray.full costs n costs_l).
    cancel (IntArray.undef_seg (&("seen")) k 50).
    cancel (IntArray.undef_seg (&("good")) k 50).
    cancel.
  - split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia.
    all: try (replace (answer + Znth c good_l 0 - Znth c good_l 0) with answer by lia; exact PreH40).
    all: first [eapply Forall_impl; [| exact Hnext_bounds] | eapply Forall_impl; [| exact (proj2 Hgood)]];
      intros v Hv; cbn in Hv |- *; lia.
Qed.

Lemma proof_of_countChoosingInns_entail_wit_8_split_goal_1 : countChoosingInns_entail_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (i = n) by lia.
  subst i.
  unfold InnsPairAnswer.
  exact (proj1 PreH27).
Qed.

Lemma proof_of_countChoosingInns_entail_wit_8_split_goal_spatial : countChoosingInns_entail_wit_8_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply (IntArray.full_to_undef_full (&("seen")) k seen_l).
  sep_apply (IntArray.full_to_undef_full (&("good")) k good_l).
  sep_apply (IntArray.undef_full_to_undef_seg (&("seen")) k).
  sep_apply (IntArray.undef_full_to_undef_seg (&("good")) k).
  sep_apply (IntArray.undef_seg_merge_to_undef_seg (&("seen")) 0 k 50 ltac:(lia)).
  sep_apply (IntArray.undef_seg_merge_to_undef_seg (&("good")) 0 k 50 ltac:(lia)).
  sep_apply (IntArray.undef_seg_to_undef_full (&("seen")) 0 50).
  sep_apply (IntArray.undef_seg_to_undef_full (&("good")) 0 50).
  rewrite !Z.mul_0_l, !Z.add_0_r, !Z.sub_0_r.
  cancel.
Qed.

Lemma proof_of_countChoosingInns_entail_wit_8 : countChoosingInns_entail_wit_8.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_countChoosingInns_entail_wit_8_split_goal_spatial.
  - Goal_apply proof_of_countChoosingInns_entail_wit_8_split_goal_1.
Qed.

