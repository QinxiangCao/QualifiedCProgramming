From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Import P049_1946C_tree_cutting_goal.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Import P049_1946C_tree_cutting_c_program.
#[local] Existing Instance P049_1946C_tree_cutting_c_program.ProgramCEnv | 0.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Import P049_1946C_tree_cutting_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_lib.
Local Open Scope sac.

Lemma proof_of_feasible_safety_wit_14_split_goal_1 : feasible_safety_wit_14_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  unfold Pre in PreH13.
  destruct PreH13 as [_ [Hnmax _]].
  pose proof (PreH16 oi ltac:(lia)) as [[[Hvertex_nonneg Hvertex_lt] _] _].
  pose proof (PreH16 (Znth oi order_data 0) ltac:(lia))
    as [[[_ _] Hparent_nonneg] Hparent_lt].
  rewrite Znth_replace_Znth_Same by lia.
  destruct (Z.eq_dec
    (Znth (Znth oi order_data 0) parent_data 0)
    (Znth oi order_data 0)) as [Heq | Hneq].
  - rewrite Heq.
    rewrite Znth_replace_Znth_Same by lia.
    lia.
  - rewrite Znth_replace_Znth_Diff by lia.
    pose proof
      (PreH11 (Znth (Znth oi order_data 0) parent_data 0) ltac:(lia))
      as [_ Hsize_upper].
    lia.
Qed.

Lemma proof_of_feasible_safety_wit_14_split_goal_2 : feasible_safety_wit_14_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (PreH16 oi ltac:(lia)) as [[[Hvertex_nonneg Hvertex_lt] _] _].
  pose proof (PreH16 (Znth oi order_data 0) ltac:(lia))
    as [[[_ _] Hparent_nonneg] Hparent_lt].
  rewrite Znth_replace_Znth_Same by lia.
  destruct (Z.eq_dec
    (Znth (Znth oi order_data 0) parent_data 0)
    (Znth oi order_data 0)) as [Heq | Hneq].
  - rewrite Heq.
    rewrite Znth_replace_Znth_Same by lia.
    lia.
  - rewrite Znth_replace_Znth_Diff by lia.
    pose proof
      (PreH11 (Znth (Znth oi order_data 0) parent_data 0) ltac:(lia))
      as [Hsize_nonneg _].
    lia.
Qed.

Lemma proof_of_feasible_safety_wit_14 : feasible_safety_wit_14.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_feasible_safety_wit_14_split_goal_1.
  - Goal_apply proof_of_feasible_safety_wit_14_split_goal_2.
Qed.

Lemma proof_of_feasible_safety_wit_24_split_goal_1 : feasible_safety_wit_24_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : Pre _ _ _ |- _ =>
    destruct H as [[Hk Hkn] [Hn Hrest]]
  end.
  lia.
Qed.

Lemma proof_of_feasible_safety_wit_24_split_goal_2 : feasible_safety_wit_24_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : Pre _ _ _ |- _ =>
    destruct H as [[Hk Hkn] [Hn Hrest]]
  end.
  lia.
Qed.

Lemma proof_of_feasible_safety_wit_24 : feasible_safety_wit_24.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_feasible_safety_wit_24_split_goal_1.
  - Goal_apply proof_of_feasible_safety_wit_24_split_goal_2.
Qed.

Lemma proof_of_feasible_entail_wit_1_split_goal_1 : feasible_entail_wit_1_split_goal_1.
Proof. LLM_pre_process ltac:(lia || int_auto). unfold SizeInitializationState. rewrite Zlength_nil. repeat split; intros; lia. Qed.



Lemma proof_of_feasible_entail_wit_1 : feasible_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_feasible_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_feasible_entail_wit_2_split_goal_1 : feasible_entail_wit_2_split_goal_1.
Proof. LLM_pre_process ltac:(lia || int_auto). eapply size_initialization_step__feasible_size_init; eauto. Qed.

Lemma proof_of_feasible_entail_wit_2 : feasible_entail_wit_2.
Proof. aggressive_pre_process. Goal_apply proof_of_feasible_entail_wit_2_split_goal_1. Qed.

Lemma proof_of_feasible_entail_wit_3 : feasible_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (size_initialization_complete__feasible_size_init nv i initialized PreH4 PreH1) as [Hi [Hlen Hones]].
  subst i.
  pose proof (cut_scan_state_initial__feasible_size_init nv kv edges minimum parent_data order_data initialized PreH5 PreH7 PreH8 ltac:(lia) Hlen Hones) as Hstate.
  Exists initialized.
  split_pure_spatial.
  - rewrite IntArray.undef_seg_empty.
    sep_apply_l_atomic (IntArray.seg_to_full size_p 0 nv initialized).
    rewrite Z.mul_0_l, Z.add_0_r.
    replace (nv - 0) with nv by lia.
    cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + intros j Hj. rewrite Hones by lia. lia.
    + intros [Hcursor Hparent].
      pose proof PreH5 as Hpre. unfold Pre in Hpre.
      assert (Hn : 2 <= nv) by intuition lia.
      pose proof (PreH8 (nv - 1) ltac:(lia)) as [[[Hvlo Hvhi] _] _].
      pose proof (PreH8 (Znth (nv - 1) order_data 0) ltac:(lia)) as [[_ _] Hphi].
      rewrite !Hones by lia. lia.
Qed.

Lemma proof_of_feasible_entail_wit_4_1_split_goal_1 : feasible_entail_wit_4_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold CutScanState in PreH17 |- *.
  destruct PreH17 as
    [Hcursor [Hcomponents [Hparentlen [Horderlen [Hrooted
     [Hnode Hcontinuation]]]]]].
  destruct Hcontinuation as
    [final_components [final_sizes
     [Hscan [Hfinal_components [Hfinal_len [Hfinal_bounds Hthreshold]]]]]].
  pose proof (PreH16 oi ltac:(lia)) as Hcurrent.
  destruct Hcurrent as [[Hvertex _] _].
  assert (Hparent_default :
      Znth (Znth oi order_data 0) parent_data (-1) =
      Znth (Znth oi order_data 0) parent_data 0).
  { apply Znth_indep. rewrite Hparentlen. exact Hvertex. }
  inversion Hscan as
    [components0 sizes0 Hdone
    | cursor0 components0 sizes0 next_components next_sizes
      final_components0 final_sizes0 Hcursor0 Hnode0 Hstep Htail];
    subst; try lia.
  unfold CutScanStep in Hstep.
  rewrite Hparent_default in Hstep.
  destruct Hstep as [cut_sizes [Hcut [Hprop Hnext_node]]].
  destruct Hcut as
    [[Hge [Hnext_components Hcut_sizes]]
    | [Hlt [Hnext_components Hcut_sizes]]]; try lia.
  destruct Hprop as
    [[Hparent Hnext_sizes] | [Hroot Hnext_sizes]]; try lia.
  subst cut_sizes next_components next_sizes.
  split; [lia |].
  split; [lia |].
  split; [exact Hparentlen |].
  split; [exact Horderlen |].
  split; [exact Hrooted |].
  split; [exact Hnext_node |].
  exists final_components, final_sizes.
  split; [exact Htail |].
  split; [exact Hfinal_components |].
  split; [exact Hfinal_len |].
  split; [exact Hfinal_bounds |].
  exact Hthreshold.
Qed.

Lemma proof_of_feasible_entail_wit_4_1_split_goal_2 : feasible_entail_wit_4_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold CutScanState in PreH17.
  destruct PreH17 as
    [Hcursor [Hcomponents [Hparentlen [Horderlen [Hrooted
     [Hnode Hcontinuation]]]]]].
  destruct Hcontinuation as
    [final_components [final_sizes
     [Hscan [Hfinal_components [Hfinal_len [Hfinal_bounds Hthreshold]]]]]].
  pose proof (PreH16 oi ltac:(lia)) as Hcurrent.
  destruct Hcurrent as [[Hvertex _] _].
  assert (Hparent_default :
      Znth (Znth oi order_data 0) parent_data (-1) =
      Znth (Znth oi order_data 0) parent_data 0).
  { apply Znth_indep. rewrite Hparentlen. exact Hvertex. }
  inversion Hscan as
    [components0 sizes0 Hdone
    | cursor0 components0 sizes0 next_components next_sizes
      final_components0 final_sizes0 Hcursor0 Hnode0 Hstep Htail];
    subst; try lia.
  unfold CutScanStep in Hstep.
  rewrite Hparent_default in Hstep.
  destruct Hstep as [cut_sizes [Hcut [Hprop Hnext_node]]].
  destruct Hcut as
    [[Hge [Hnext_components Hcut_sizes]]
    | [Hlt [Hnext_components Hcut_sizes]]]; try lia.
  destruct Hprop as
    [[Hparent Hnext_sizes] | [Hroot Hnext_sizes]]; try lia.
  subst cut_sizes next_components next_sizes.
  unfold CutScanNodeBounds in Hnext_node.
  destruct Hnext_node as [Hnext_len [Hnext_bounds Hnext_addition]].
  pose proof (PreH16 (oi - 1) ltac:(lia)) as Hnext_info.
  destruct Hnext_info as [[Hnext_vertex _] _].
  assert (Hnext_parent_default :
      Znth (Znth (oi - 1) order_data 0) parent_data (-1) =
      Znth (Znth (oi - 1) order_data 0) parent_data 0).
  { apply Znth_indep. rewrite Hparentlen. exact Hnext_vertex. }
  rewrite Hnext_parent_default in Hnext_addition.
  apply Hnext_addition; lia.
Qed.

Lemma proof_of_feasible_entail_wit_4_1_split_goal_3 : feasible_entail_wit_4_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto); try tauto; try (repeat split; eauto; try lia).
  pose proof (PreH16 oi ltac:(lia)) as [[Hvertex Hparent_lo] Hparent_hi].
  pose proof (PreH16 (Znth oi order_data 0) Hvertex) as [[_ Hp_lo] Hp_hi].
  rewrite Znth_replace_Znth_Same by lia.
  rewrite Z.add_0_r, replace_Znth_Znth.
  destruct (Z.eq_dec j (Znth oi order_data 0)) as [Heq|Hneq].
  - subst j. rewrite Znth_replace_Znth_Same by lia. lia.
  - rewrite Znth_replace_Znth_Diff by lia. apply PreH11. exact H.
Qed.

Lemma proof_of_feasible_entail_wit_4_1_split_goal_4 : feasible_entail_wit_4_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold CutScanState in PreH17.
  destruct PreH17 as
    [Hcursor [Hcomponents [Hparentlen [Horderlen [Hrooted
     [Hnode Hcontinuation]]]]]].
  destruct Hcontinuation as
    [final_components [final_sizes
     [Hscan [Hfinal_components [Hfinal_len [Hfinal_bounds Hthreshold]]]]]].
  pose proof (PreH16 oi ltac:(lia)) as Hcurrent.
  destruct Hcurrent as [[Hvertex _] _].
  assert (Hparent_default :
      Znth (Znth oi order_data 0) parent_data (-1) =
      Znth (Znth oi order_data 0) parent_data 0).
  { apply Znth_indep. rewrite Hparentlen. exact Hvertex. }
  inversion Hscan as
    [components0 sizes0 Hdone
    | cursor0 components0 sizes0 next_components next_sizes
      final_components0 final_sizes0 Hcursor0 Hnode0 Hstep Htail];
    subst; try lia.
  unfold CutScanStep in Hstep.
  rewrite Hparent_default in Hstep.
  destruct Hstep as [cut_sizes [Hcut [Hprop Hnext_node]]].
  destruct Hcut as
    [[Hge [Hnext_components Hcut_sizes]]
    | [Hlt [Hnext_components Hcut_sizes]]]; try lia.
  destruct Hprop as
    [[Hparent Hnext_sizes] | [Hroot Hnext_sizes]]; try lia.
  subst cut_sizes next_components next_sizes.
  unfold CutScanNodeBounds in Hnext_node.
  exact (proj1 Hnext_node).
Qed.





Lemma proof_of_feasible_entail_wit_4_1 : feasible_entail_wit_4_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_feasible_entail_wit_4_1_split_goal_1.
  - Goal_apply proof_of_feasible_entail_wit_4_1_split_goal_2.
  - Goal_apply proof_of_feasible_entail_wit_4_1_split_goal_3.
  - Goal_apply proof_of_feasible_entail_wit_4_1_split_goal_4.
Qed.

Lemma proof_of_feasible_entail_wit_4_2_split_goal_1 : feasible_entail_wit_4_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold CutScanState in PreH17 |- *.
  destruct PreH17 as
    [Hcursor [Hcomponents [Hparentlen [Horderlen [Hrooted
     [Hnode Hcontinuation]]]]]].
  destruct Hcontinuation as
    [final_components [final_sizes
     [Hscan [Hfinal_components [Hfinal_len [Hfinal_bounds Hthreshold]]]]]].
  pose proof (PreH16 oi ltac:(lia)) as Hcurrent.
  destruct Hcurrent as [[Hvertex _] _].
  assert (Hparent_default :
      Znth (Znth oi order_data 0) parent_data (-1) =
      Znth (Znth oi order_data 0) parent_data 0).
  { apply Znth_indep. rewrite Hparentlen. exact Hvertex. }
  inversion Hscan as
    [components0 sizes0 Hdone
    | cursor0 components0 sizes0 next_components next_sizes
      final_components0 final_sizes0 Hcursor0 Hnode0 Hstep Htail];
    subst; try lia.
  unfold CutScanStep in Hstep.
  rewrite Hparent_default in Hstep.
  destruct Hstep as [cut_sizes [Hcut [Hprop Hnext_node]]].
  destruct Hcut as
    [[Hge [Hnext_components Hcut_sizes]]
    | [Hlt [Hnext_components Hcut_sizes]]]; try lia.
  destruct Hprop as
    [[Hparent Hnext_sizes] | [Hroot Hnext_sizes]]; try lia.
  subst cut_sizes next_components next_sizes.
  split; [lia |].
  split; [lia |].
  split; [exact Hparentlen |].
  split; [exact Horderlen |].
  split; [exact Hrooted |].
  split; [exact Hnext_node |].
  exists final_components, final_sizes.
  split; [exact Htail |].
  split; [exact Hfinal_components |].
  split; [exact Hfinal_len |].
  split; [exact Hfinal_bounds |].
  exact Hthreshold.
Qed.

Lemma proof_of_feasible_entail_wit_4_2_split_goal_2 : feasible_entail_wit_4_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold CutScanState in PreH17.
  destruct PreH17 as
    [Hcursor [Hcomponents [Hparentlen [Horderlen [Hrooted
     [Hnode Hcontinuation]]]]]].
  destruct Hcontinuation as
    [final_components [final_sizes
     [Hscan [Hfinal_components [Hfinal_len [Hfinal_bounds Hthreshold]]]]]].
  pose proof (PreH16 oi ltac:(lia)) as Hcurrent.
  destruct Hcurrent as [[Hvertex _] _].
  assert (Hparent_default :
      Znth (Znth oi order_data 0) parent_data (-1) =
      Znth (Znth oi order_data 0) parent_data 0).
  { apply Znth_indep. rewrite Hparentlen. exact Hvertex. }
  inversion Hscan as
    [components0 sizes0 Hdone
    | cursor0 components0 sizes0 next_components next_sizes
      final_components0 final_sizes0 Hcursor0 Hnode0 Hstep Htail];
    subst; try lia.
  unfold CutScanStep in Hstep.
  rewrite Hparent_default in Hstep.
  destruct Hstep as [cut_sizes [Hcut [Hprop Hnext_node]]].
  destruct Hcut as
    [[Hge [Hnext_components Hcut_sizes]]
    | [Hlt [Hnext_components Hcut_sizes]]]; try lia.
  destruct Hprop as
    [[Hparent Hnext_sizes] | [Hroot Hnext_sizes]]; try lia.
  subst cut_sizes next_components next_sizes.
  unfold CutScanNodeBounds in Hnext_node.
  destruct Hnext_node as [Hnext_len [Hnext_bounds Hnext_addition]].
  pose proof (PreH16 (oi - 1) ltac:(lia)) as Hnext_info.
  destruct Hnext_info as [[Hnext_vertex _] _].
  assert (Hnext_parent_default :
      Znth (Znth (oi - 1) order_data 0) parent_data (-1) =
      Znth (Znth (oi - 1) order_data 0) parent_data 0).
  { apply Znth_indep. rewrite Hparentlen. exact Hnext_vertex. }
  rewrite Hnext_parent_default in Hnext_addition.
  apply Hnext_addition; lia.
Qed.

Lemma proof_of_feasible_entail_wit_4_2_split_goal_3 : feasible_entail_wit_4_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(try reflexivity; try lia; try congruence; try assumption).
  pose proof (PreH16 oi ltac:(lia)) as [[Hvertex Hparent_lo] Hparent_hi].
  pose proof (PreH16 (Znth oi order_data 0) Hvertex) as [[_ Hp_lo] Hp_hi].
  pose proof (PreH11 (Znth oi order_data 0) Hvertex) as Hchild.
  pose proof (PreH11 (Znth (Znth oi order_data 0) parent_data 0) ltac:(lia)) as Hparent.
  pose proof (PreH12 ltac:(lia)) as Hsum.
  destruct (Z.eq_dec j (Znth (Znth oi order_data 0) parent_data 0)) as [Heq|Hneq].
  - subst j. rewrite Znth_replace_Znth_Same by lia. lia.
  - rewrite Znth_replace_Znth_Diff by lia. apply PreH11. exact H.
Qed.

Lemma proof_of_feasible_entail_wit_4_2_split_goal_4 : feasible_entail_wit_4_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold CutScanState in PreH17.
  destruct PreH17 as
    [Hcursor [Hcomponents [Hparentlen [Horderlen [Hrooted
     [Hnode Hcontinuation]]]]]].
  destruct Hcontinuation as
    [final_components [final_sizes
     [Hscan [Hfinal_components [Hfinal_len [Hfinal_bounds Hthreshold]]]]]].
  pose proof (PreH16 oi ltac:(lia)) as Hcurrent.
  destruct Hcurrent as [[Hvertex _] _].
  assert (Hparent_default :
      Znth (Znth oi order_data 0) parent_data (-1) =
      Znth (Znth oi order_data 0) parent_data 0).
  { apply Znth_indep. rewrite Hparentlen. exact Hvertex. }
  inversion Hscan as
    [components0 sizes0 Hdone
    | cursor0 components0 sizes0 next_components next_sizes
      final_components0 final_sizes0 Hcursor0 Hnode0 Hstep Htail];
    subst; try lia.
  unfold CutScanStep in Hstep.
  rewrite Hparent_default in Hstep.
  destruct Hstep as [cut_sizes [Hcut [Hprop Hnext_node]]].
  destruct Hcut as
    [[Hge [Hnext_components Hcut_sizes]]
    | [Hlt [Hnext_components Hcut_sizes]]]; try lia.
  destruct Hprop as
    [[Hparent Hnext_sizes] | [Hroot Hnext_sizes]]; try lia.
  subst cut_sizes next_components next_sizes.
  unfold CutScanNodeBounds in Hnext_node.
  exact (proj1 Hnext_node).
Qed.





Lemma proof_of_feasible_entail_wit_4_2 : feasible_entail_wit_4_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_feasible_entail_wit_4_2_split_goal_1.
  - Goal_apply proof_of_feasible_entail_wit_4_2_split_goal_2.
  - Goal_apply proof_of_feasible_entail_wit_4_2_split_goal_3.
  - Goal_apply proof_of_feasible_entail_wit_4_2_split_goal_4.
Qed.

Lemma proof_of_feasible_entail_wit_4_3_split_goal_1 : feasible_entail_wit_4_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold CutScanState in PreH17 |- *.
  destruct PreH17 as
    [Hcursor [Hcomponents [Hparentlen [Horderlen [Hrooted
     [Hnode Hcontinuation]]]]]].
  destruct Hcontinuation as
    [final_components [final_sizes
     [Hscan [Hfinal_components [Hfinal_len [Hfinal_bounds Hthreshold]]]]]].
  pose proof (PreH16 oi ltac:(lia)) as Hcurrent.
  destruct Hcurrent as [[Hvertex _] _].
  assert (Hparent_default :
      Znth (Znth oi order_data 0) parent_data (-1) =
      Znth (Znth oi order_data 0) parent_data 0).
  { apply Znth_indep. rewrite Hparentlen. exact Hvertex. }
  inversion Hscan as
    [components0 sizes0 Hdone
    | cursor0 components0 sizes0 next_components next_sizes
      final_components0 final_sizes0 Hcursor0 Hnode0 Hstep Htail];
    subst; try lia.
  unfold CutScanStep in Hstep.
  rewrite Hparent_default in Hstep.
  destruct Hstep as [cut_sizes [Hcut [Hprop Hnext_node]]].
  destruct Hcut as
    [[Hge [Hnext_components Hcut_sizes]]
    | [Hlt [Hnext_components Hcut_sizes]]]; try lia.
  destruct Hprop as
    [[Hparent Hnext_sizes] | [Hroot Hnext_sizes]]; try lia.
  subst cut_sizes next_components next_sizes.
  split; [lia |].
  split; [lia |].
  split; [exact Hparentlen |].
  split; [exact Horderlen |].
  split; [exact Hrooted |].
  split; [exact Hnext_node |].
  exists final_components, final_sizes.
  split; [exact Htail |].
  split; [exact Hfinal_components |].
  split; [exact Hfinal_len |].
  split; [exact Hfinal_bounds |].
  exact Hthreshold.
Qed.

Lemma proof_of_feasible_entail_wit_4_3_split_goal_2 : feasible_entail_wit_4_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold CutScanState in PreH17.
  destruct PreH17 as
    [Hcursor [Hcomponents [Hparentlen [Horderlen [Hrooted
     [Hnode Hcontinuation]]]]]].
  destruct Hcontinuation as
    [final_components [final_sizes
     [Hscan [Hfinal_components [Hfinal_len [Hfinal_bounds Hthreshold]]]]]].
  pose proof (PreH16 oi ltac:(lia)) as Hcurrent.
  destruct Hcurrent as [[Hvertex _] _].
  assert (Hparent_default :
      Znth (Znth oi order_data 0) parent_data (-1) =
      Znth (Znth oi order_data 0) parent_data 0).
  { apply Znth_indep. rewrite Hparentlen. exact Hvertex. }
  inversion Hscan as
    [components0 sizes0 Hdone
    | cursor0 components0 sizes0 next_components next_sizes
      final_components0 final_sizes0 Hcursor0 Hnode0 Hstep Htail];
    subst; try lia.
  unfold CutScanStep in Hstep.
  rewrite Hparent_default in Hstep.
  destruct Hstep as [cut_sizes [Hcut [Hprop Hnext_node]]].
  destruct Hcut as
    [[Hge [Hnext_components Hcut_sizes]]
    | [Hlt [Hnext_components Hcut_sizes]]]; try lia.
  destruct Hprop as
    [[Hparent Hnext_sizes] | [Hroot Hnext_sizes]]; try lia.
  subst cut_sizes next_components next_sizes.
  unfold CutScanNodeBounds in Hnext_node.
  destruct Hnext_node as [Hnext_len [Hnext_bounds Hnext_addition]].
  pose proof (PreH16 (oi - 1) ltac:(lia)) as Hnext_info.
  destruct Hnext_info as [[Hnext_vertex _] _].
  assert (Hnext_parent_default :
      Znth (Znth (oi - 1) order_data 0) parent_data (-1) =
      Znth (Znth (oi - 1) order_data 0) parent_data 0).
  { apply Znth_indep. rewrite Hparentlen. exact Hnext_vertex. }
  rewrite Hnext_parent_default in Hnext_addition.
  apply Hnext_addition; lia.
Qed.

Lemma proof_of_feasible_entail_wit_4_3_split_goal_3 : feasible_entail_wit_4_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(try reflexivity; try lia; try congruence; try assumption).
  pose proof (PreH16 oi ltac:(lia)) as [[Hvertex _] _].
  destruct (Z.eq_dec j (Znth oi order_data 0)) as [Heq|Hneq].
  - subst j. rewrite Znth_replace_Znth_Same by lia. lia.
  - rewrite Znth_replace_Znth_Diff by lia. apply PreH11. exact H.
Qed.

Lemma proof_of_feasible_entail_wit_4_3_split_goal_4 : feasible_entail_wit_4_3_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold CutScanState in PreH17.
  destruct PreH17 as
    [Hcursor [Hcomponents [Hparentlen [Horderlen [Hrooted
     [Hnode Hcontinuation]]]]]].
  destruct Hcontinuation as
    [final_components [final_sizes
     [Hscan [Hfinal_components [Hfinal_len [Hfinal_bounds Hthreshold]]]]]].
  pose proof (PreH16 oi ltac:(lia)) as Hcurrent.
  destruct Hcurrent as [[Hvertex _] _].
  assert (Hparent_default :
      Znth (Znth oi order_data 0) parent_data (-1) =
      Znth (Znth oi order_data 0) parent_data 0).
  { apply Znth_indep. rewrite Hparentlen. exact Hvertex. }
  inversion Hscan as
    [components0 sizes0 Hdone
    | cursor0 components0 sizes0 next_components next_sizes
      final_components0 final_sizes0 Hcursor0 Hnode0 Hstep Htail];
    subst; try lia.
  unfold CutScanStep in Hstep.
  rewrite Hparent_default in Hstep.
  destruct Hstep as [cut_sizes [Hcut [Hprop Hnext_node]]].
  destruct Hcut as
    [[Hge [Hnext_components Hcut_sizes]]
    | [Hlt [Hnext_components Hcut_sizes]]]; try lia.
  destruct Hprop as
    [[Hparent Hnext_sizes] | [Hroot Hnext_sizes]]; try lia.
  subst cut_sizes next_components next_sizes.
  unfold CutScanNodeBounds in Hnext_node.
  exact (proj1 Hnext_node).
Qed.





Lemma proof_of_feasible_entail_wit_4_3 : feasible_entail_wit_4_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_feasible_entail_wit_4_3_split_goal_1.
  - Goal_apply proof_of_feasible_entail_wit_4_3_split_goal_2.
  - Goal_apply proof_of_feasible_entail_wit_4_3_split_goal_3.
  - Goal_apply proof_of_feasible_entail_wit_4_3_split_goal_4.
Qed.

Lemma proof_of_feasible_entail_wit_4_4_split_goal_1 : feasible_entail_wit_4_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold CutScanState in PreH17 |- *.
  destruct PreH17 as
    [Hcursor [Hcomponents [Hparentlen [Horderlen [Hrooted
     [Hnode Hcontinuation]]]]]].
  destruct Hcontinuation as
    [final_components [final_sizes
     [Hscan [Hfinal_components [Hfinal_len [Hfinal_bounds Hthreshold]]]]]].
  pose proof (PreH16 oi ltac:(lia)) as Hcurrent.
  destruct Hcurrent as [[Hvertex _] _].
  assert (Hparent_default :
      Znth (Znth oi order_data 0) parent_data (-1) =
      Znth (Znth oi order_data 0) parent_data 0).
  { apply Znth_indep. rewrite Hparentlen. exact Hvertex. }
  inversion Hscan as
    [components0 sizes0 Hdone
    | cursor0 components0 sizes0 next_components next_sizes
      final_components0 final_sizes0 Hcursor0 Hnode0 Hstep Htail];
    subst; try lia.
  unfold CutScanStep in Hstep.
  rewrite Hparent_default in Hstep.
  destruct Hstep as [cut_sizes [Hcut [Hprop Hnext_node]]].
  destruct Hcut as
    [[Hge [Hnext_components Hcut_sizes]]
    | [Hlt [Hnext_components Hcut_sizes]]]; try lia.
  destruct Hprop as
    [[Hparent Hnext_sizes] | [Hroot Hnext_sizes]]; try lia.
  subst cut_sizes next_components next_sizes.
  split; [lia |].
  split; [lia |].
  split; [exact Hparentlen |].
  split; [exact Horderlen |].
  split; [exact Hrooted |].
  split; [exact Hnext_node |].
  exists final_components, final_sizes.
  split; [exact Htail |].
  split; [exact Hfinal_components |].
  split; [exact Hfinal_len |].
  split; [exact Hfinal_bounds |].
  exact Hthreshold.
Qed.

Lemma proof_of_feasible_entail_wit_4_4_split_goal_2 : feasible_entail_wit_4_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold CutScanState in PreH17.
  destruct PreH17 as
    [Hcursor [Hcomponents [Hparentlen [Horderlen [Hrooted
     [Hnode Hcontinuation]]]]]].
  destruct Hcontinuation as
    [final_components [final_sizes
     [Hscan [Hfinal_components [Hfinal_len [Hfinal_bounds Hthreshold]]]]]].
  pose proof (PreH16 oi ltac:(lia)) as Hcurrent.
  destruct Hcurrent as [[Hvertex _] _].
  assert (Hparent_default :
      Znth (Znth oi order_data 0) parent_data (-1) =
      Znth (Znth oi order_data 0) parent_data 0).
  { apply Znth_indep. rewrite Hparentlen. exact Hvertex. }
  inversion Hscan as
    [components0 sizes0 Hdone
    | cursor0 components0 sizes0 next_components next_sizes
      final_components0 final_sizes0 Hcursor0 Hnode0 Hstep Htail];
    subst; try lia.
  unfold CutScanStep in Hstep.
  rewrite Hparent_default in Hstep.
  destruct Hstep as [cut_sizes [Hcut [Hprop Hnext_node]]].
  destruct Hcut as
    [[Hge [Hnext_components Hcut_sizes]]
    | [Hlt [Hnext_components Hcut_sizes]]]; try lia.
  destruct Hprop as
    [[Hparent Hnext_sizes] | [Hroot Hnext_sizes]]; try lia.
  subst cut_sizes next_components next_sizes.
  unfold CutScanNodeBounds in Hnext_node.
  destruct Hnext_node as [Hnext_len [Hnext_bounds Hnext_addition]].
  pose proof (PreH16 (oi - 1) ltac:(lia)) as Hnext_info.
  destruct Hnext_info as [[Hnext_vertex _] _].
  assert (Hnext_parent_default :
      Znth (Znth (oi - 1) order_data 0) parent_data (-1) =
      Znth (Znth (oi - 1) order_data 0) parent_data 0).
  { apply Znth_indep. rewrite Hparentlen. exact Hnext_vertex. }
  rewrite Hnext_parent_default in Hnext_addition.
  apply Hnext_addition; lia.
Qed.

Lemma proof_of_feasible_entail_wit_4_4 : feasible_entail_wit_4_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_feasible_entail_wit_4_4_split_goal_1.
  - Goal_apply proof_of_feasible_entail_wit_4_4_split_goal_2.
Qed.

Lemma proof_of_feasible_return_wit_1_split_goal_1 : feasible_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | H : CutScanState ?n ?k ?edges ?minimum ?cursor ?components ?parents ?order ?sizes |- _ =>
    pose proof (cut_scan_terminal_threshold__feasible_returns
      n k edges minimum cursor components parents order sizes ltac:(lia) H) as Hthreshold
  end.
  rewrite <- Hthreshold. lia.
Qed.

Lemma proof_of_feasible_return_wit_1 : feasible_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_feasible_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_feasible_return_wit_2_split_goal_1 : feasible_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | H : CutScanState ?n ?k ?edges ?minimum ?cursor ?components ?parents ?order ?sizes |- _ =>
    pose proof (cut_scan_terminal_threshold__feasible_returns
      n k edges minimum cursor components parents order sizes ltac:(lia) H) as Hthreshold
  end.
  rewrite <- Hthreshold. lia.
Qed.

Lemma proof_of_feasible_return_wit_2 : feasible_return_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_feasible_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_solver_safety_wit_38_split_goal_1 : solver_safety_wit_38_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial; destruct PreH14 as [[Hk Hkn] [Hn Hrest]]; int_auto.
Qed.

Lemma proof_of_solver_safety_wit_38_split_goal_2 : solver_safety_wit_38_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial; destruct PreH14 as [[Hk Hkn] [Hn Hrest]]; int_auto.
Qed.

Lemma proof_of_solver_safety_wit_38 : solver_safety_wit_38.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_38_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_38_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_39_split_goal_1 : solver_safety_wit_39_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial; destruct PreH14 as [[Hk Hkn] [Hn Hrest]]; int_auto.
Qed.

Lemma proof_of_solver_safety_wit_39_split_goal_2 : solver_safety_wit_39_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial; destruct PreH14 as [[Hk Hkn] [Hn Hrest]]; int_auto.
Qed.

Lemma proof_of_solver_safety_wit_39 : solver_safety_wit_39.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_39_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_39_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_43_split_goal_1 : solver_safety_wit_43_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: unfold Pre in PreH15; lia.
Qed.

Lemma proof_of_solver_safety_wit_43_split_goal_2 : solver_safety_wit_43_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: lia.
Qed.

Lemma proof_of_solver_safety_wit_43 : solver_safety_wit_43.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_43_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_43_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_45_split_goal_1 : solver_safety_wit_45_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (midpoint_bounds__solver_search_transitions lo hi ltac:(lia) ltac:(lia)) as Hmid.
  match goal with H : Pre _ _ _ |- _ => destruct H as [_ [Hnmax _]] end.
  dump_pre_spatial.
  int_auto.
Qed.

Lemma proof_of_solver_safety_wit_45_split_goal_2 : solver_safety_wit_45_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (midpoint_bounds__solver_search_transitions lo hi ltac:(lia) ltac:(lia)) as Hmid.
  match goal with H : Pre _ _ _ |- _ => destruct H as [_ [Hnmax _]] end.
  dump_pre_spatial.
  int_auto.
Qed.

Lemma proof_of_solver_safety_wit_45 : solver_safety_wit_45.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_45_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_45_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_47_split_goal_1 : solver_safety_wit_47_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (midpoint_bounds__solver_search_transitions lo hi ltac:(lia) ltac:(lia)) as Hmid.
  match goal with H : Pre _ _ _ |- _ => destruct H as [_ [Hnmax _]] end.
  dump_pre_spatial.
  int_auto.
Qed.

Lemma proof_of_solver_safety_wit_47_split_goal_2 : solver_safety_wit_47_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (midpoint_bounds__solver_search_transitions lo hi ltac:(lia) ltac:(lia)) as Hmid.
  match goal with H : Pre _ _ _ |- _ => destruct H as [_ [Hnmax _]] end.
  dump_pre_spatial.
  int_auto.
Qed.

Lemma proof_of_solver_safety_wit_47 : solver_safety_wit_47.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_47_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_47_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_1_split_goal_1 : solver_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  intros j Hj.
  specialize (PreH8 j ltac:(lia)).
  specialize (PreH14 j ltac:(lia)).
  lia.
Qed.

Lemma proof_of_solver_entail_wit_1_split_goal_2 : solver_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_entail_wit_1_split_goal_3 : solver_entail_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_entail_wit_1_split_goal_spatial : solver_entail_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst nn.
  rewrite PreH7.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval nv).
  cancel.
Qed.

Lemma proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_1_split_goal_spatial.
  - Goal_apply proof_of_solver_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_1_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_1_split_goal_3.
Qed.

Lemma proof_of_solver_entail_wit_2_split_goal_1 : solver_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z_lt_ge_dec q i).
  - rewrite app_Znth1 by lia. apply PreH9. lia.
  - assert (q=i) by lia. subst q. rewrite app_Znth2 by lia.
    rewrite PreH8, Z.sub_diag, Znth0_cons. reflexivity.
Qed.

Lemma proof_of_solver_entail_wit_2_split_goal_2 : solver_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
Qed.

Lemma proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_2_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_3_split_goal_1 : solver_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold Pre in PreH5.
  destruct PreH5 as [_ [_ [_ [_ [_ [_ [Hfresh _]]]]]]].
  apply Hfresh.
Qed.

Lemma proof_of_solver_entail_wit_3_split_goal_2 : solver_entail_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply adjacency_build_empty__solver_adjacency_build; try lia.
  intros u Hu.
  rewrite <- (Znth_indep head_init u 0 (-1)) by lia.
  apply PreH9. lia.
Qed.

Lemma proof_of_solver_entail_wit_3_split_goal_3 : solver_entail_wit_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: reflexivity.
Qed.

Lemma proof_of_solver_entail_wit_3_split_goal_4 : solver_entail_wit_3_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: reflexivity.
Qed.









Lemma proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_3_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_3_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_3_split_goal_3.
  - Goal_apply proof_of_solver_entail_wit_3_split_goal_4.
Qed.

Lemma proof_of_solver_entail_wit_4_split_goal_1 : solver_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold Pre in PreH5.
  destruct PreH5 as [_ [_ [_ [_ [_ [_ [Hfresh _]]]]]]].
  apply Hfresh.
Qed.

Lemma proof_of_solver_entail_wit_4_split_goal_2 : solver_entail_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  specialize (PreH14 i ltac:(lia)).
  destruct PreH14 as [[[[Hu Hev0] Hv] Heu] Hev].
  repeat rewrite <- app_assoc.
  change (AdjacencyBuildState nv edges (i + 1)
    (replace_Znth (Znth i ev_data 0) (2 * i + 1)
      (replace_Znth (Znth i eu_data 0) (2 * i) head_data))
    (to_done ++ Znth i ev_data 0 :: Znth i eu_data 0 :: nil)
    (next_done ++ Znth (Znth i eu_data 0) head_data 0 ::
      Znth (Znth i ev_data 0)
        (replace_Znth (Znth i eu_data 0) (2 * i) head_data) 0 :: nil)).
  rewrite (Znth_indep head_data (Znth i eu_data 0) 0 (-1)) by lia.
  rewrite (Znth_indep
    (replace_Znth (Znth i eu_data 0) (2 * i) head_data)
    (Znth i ev_data 0) 0 (-1)) by
    (rewrite Zlength_replace_Znth__solver_adjacency_build; lia).
  pose proof PreH5 as Hpre.
  unfold Pre in Hpre. destruct Hpre as [_ [_ [Hedges _]]].
  assert (Hindex : 0 <= i < Zlength edges) by lia.
  apply (adjacency_build_extend__solver_adjacency_build
    nv edges i head_data to_done next_done
    (Znth i eu_data 0) (Znth i ev_data 0) (@inhabitant (Z * Z) H0));
    try assumption; try lia.
  destruct (Znth i edges (@inhabitant (Z * Z) H0)) as [a b] eqn:Hedge.
  simpl in Heu, Hev. f_equal; lia.
Qed.

Lemma proof_of_solver_entail_wit_4_split_goal_3 : solver_entail_wit_4_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Zlength_app. repeat rewrite Zlength_cons.
  rewrite Zlength_nil. lia.
Qed.

Lemma proof_of_solver_entail_wit_4_split_goal_4 : solver_entail_wit_4_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Zlength_app. repeat rewrite Zlength_cons.
  rewrite Zlength_nil. lia.
Qed.

Lemma proof_of_solver_entail_wit_4_split_goal_5 : solver_entail_wit_4_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Zlength_replace_Znth__solver_adjacency_build.
  exact PreH9.
Qed.

Lemma proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_4_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_4_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_4_split_goal_3.
  - Goal_apply proof_of_solver_entail_wit_4_split_goal_4.
  - Goal_apply proof_of_solver_entail_wit_4_split_goal_5.
Qed.

Lemma proof_of_solver_entail_wit_5_split_goal_1 : solver_entail_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (i = nv - 1) by lia. subst i.
  apply adjacency_build_complete__solver_adjacency_build; try assumption.
  unfold Pre in PreH5.
  destruct PreH5 as [_ [_ [Hedges _]]]. exact Hedges.
Qed.

Lemma proof_of_solver_entail_wit_5 : solver_entail_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_5_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_6 : solver_entail_wit_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists head_p to_p next_p retval retval_2 retval_3 head_data to_data next_data (0 :: nil) (Some (-1) :: repeat None (Z.to_nat (nv - 1))).
  split_pure_spatial.
  - sep_apply_l_atomic
      (IntArray.undef_seg_to_mixed_seg retval 1 nv).
    sep_apply_l_atomic
      (IntArray.mixed_full_to_undef_full retval_3 nv cells).
    pose proof (IntArray.mixed_seg_to_mixed_full retval 0 nv
      (Some (-1) :: repeat None (Z.to_nat (nv - 1)))) as Hfull.
    rewrite Z.mul_0_l, Z.add_0_r, Z.sub_0_r in Hfull.
    sep_apply_r_atomic Hfull.
    rewrite (IntArray.mixed_seg_unfold retval 0 nv
      (repeat None (Z.to_nat (nv - 1))) (Some (-1))).
    rewrite (IntArray.seg_unfold retval_2 0 1 nil 0).
    IntArray.ArraySimplify.
    rewrite ?Z.mul_0_l, ?Z.add_0_r.
    LLM_pre_process ltac:(lia || int_auto).
  - split_pures.
    all: dump_pre_spatial.
    all: try lia; try assumption.
    + rewrite Zlength_cons, Zlength_nil. lia.
    + rewrite Zlength_cons, Zlength_correct, repeat_length. lia.
    + intros q Hq.
      assert (q = 0) by lia. subst q.
      rewrite !Znth0_cons.
      split; [split; lia |].
      exists (-1). repeat split; lia.
    + intros q Hq.
      unfold AdjacencyModel in PreH11.
      destruct PreH11 as
        [_ [_ [_ [_ [_ [Hslots _]]]]]].
      specialize (Hslots q Hq).
      rewrite (Znth_indep next_data q 0 (-1)) by lia.
      destruct Hslots as [Hto [Hminus | Hnext]].
      * repeat split; try tauto; lia.
      * repeat split; try tauto; lia.
    + unfold Pre in PreH10. tauto.
    + exact (root_traversal_entry__solver_traversal_init
        nv kv edges PreH10).
Qed.

Lemma proof_of_solver_entail_wit_7 : solver_entail_wit_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof PreH12 as Hall_vertices.
  specialize (PreH12 i ltac:(lia)).
  destruct PreH12 as [Hvertex [parent_v [[Hparent Hparent_low] Hparent_high]]].
  assert (Hparent_none :
      Znth (Znth i order_data 0) parent_cells None = Some parent_v).
  { rewrite (Znth_indep parent_cells (Znth i order_data 0)
      None inhabitant) by lia.
    exact Hparent. }
  Exists head_p to_p next_p parent_p order_p size_p head_data to_data next_data order_data parent_cells parent_v.
  split_pure_spatial.
  - sep_apply_l_atomic
      (IntArray.mixed_full_split_to_mixed_missing_i
        parent_p (Znth i order_data 0) nv parent_cells None
        ltac:(lia)).
    rewrite Hparent_none.
    sep_apply_l_atomic (IntArray.mixed_seg_single parent_p
      (Znth i order_data 0) (Some parent_v)).
    rewrite IntArray.mixed_seg_unfold, IntArray.mixed_seg_empty.
    replace (i - 0) with i by lia.
    LLM_pre_process ltac:(lia || int_auto).
  - split_pures.
    all: dump_pre_spatial.
    all: try lia; try assumption.
    all: replace (i - 0) with i by lia.
    all: try tauto; try exact Hparent.
Qed.

Lemma proof_of_solver_entail_wit_8_split_goal_1 : solver_entail_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hparent_none :
      Znth v parent_cells None = Some parent_v).
  { rewrite (Znth_indep parent_cells v None inhabitant)
      by lia.
    exact PreH11. }
  pose proof
    (traversal_adj_enter__solver_traversal_init
      nv kv edges i order_data parent_cells
      head_data to_data next_data v parent_v
      PreH19 PreH21 PreH22 ltac:(lia) PreH8 Hparent_none) as Hstate.
  unfold TraversalAdjState in Hstate.
  destruct Hstate as
    [_ [_ [_ [_ [_ [_ [_ [_ [Hcurrent _]]]]]]]]].
  rewrite <- (Znth_indep head_data v 0 (-1) ltac:(lia)) in Hcurrent.
  specialize (Hcurrent (proj1 H) (proj2 H)).
  lia.
Qed.

Lemma proof_of_solver_entail_wit_8_split_goal_2 : solver_entail_wit_8_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hparent_none :
      Znth v parent_cells None = Some parent_v).
  { rewrite (Znth_indep parent_cells v None inhabitant)
      by lia.
    exact PreH11. }
  rewrite (Znth_indep head_data v 0 (-1)) by lia.
  eapply traversal_adj_enter__solver_traversal_init; eauto; lia.
Qed.

Lemma proof_of_solver_entail_wit_8_split_goal_3 : solver_entail_wit_8_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold AdjacencyModel in PreH21.
  destruct PreH21 as
    [_ [_ [_ [_ [Hheads _]]]]].
  specialize (Hheads v ltac:(lia)).
  rewrite (Znth_indep head_data v 0 (-1)) by lia.
  destruct Hheads; lia.
Qed.

Lemma proof_of_solver_entail_wit_8_split_goal_4 : solver_entail_wit_8_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold AdjacencyModel in PreH21.
  destruct PreH21 as
    [_ [_ [_ [_ [Hheads _]]]]].
  specialize (Hheads v ltac:(lia)).
  rewrite (Znth_indep head_data v 0 (-1)) by lia.
  destruct Hheads; lia.
Qed.











Lemma proof_of_solver_entail_wit_8 : solver_entail_wit_8.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_8_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_8_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_8_split_goal_3.
  - Goal_apply proof_of_solver_entail_wit_8_split_goal_4.
Qed.

Lemma proof_of_solver_entail_wit_10_split_goal_1 : solver_entail_wit_10_split_goal_1.
Proof.
  LLM_pre_process ltac:(
    eapply traversal_finish_entry__solver_traversal_steps;
    [lia | exact PreH11 | subst e; exact PreH25]).
Qed.





Lemma proof_of_solver_entail_wit_10 : solver_entail_wit_10.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_10_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_11_1_split_goal_1 : solver_entail_wit_11_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  assert (Hdefault : Znth e next_data 0 = Znth e next_data (-1)).
  { apply Znth_default_irrelevant__solver_traversal_steps.
    rewrite PreH33. lia. }
  rewrite Hdefault in *.
  pose proof (traversal_adj_append_next_length__solver_traversal_steps
    nv kv edges i order_data parent_cells head_data to_data
    next_data v parent_v e PreH38 PreH39 PreH40 ltac:(
      rewrite PreH34; exact PreH20) PreH27 PreH17 PreH16 PreH41
    ltac:(tauto) ltac:(tauto)) as Hlength.
  rewrite Zlength_app, Zlength_cons, Zlength_nil, PreH34 in Hlength.
  lia.
Qed.

Lemma proof_of_solver_entail_wit_11_1_split_goal_2 : solver_entail_wit_11_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  assert (Hdefault : Znth e next_data 0 = Znth e next_data (-1)).
  { apply Znth_default_irrelevant__solver_traversal_steps.
    rewrite PreH33. lia. }
  rewrite Hdefault.
  eapply traversal_adj_append_advance__solver_traversal_steps;
    [exact PreH38 | exact PreH39 | exact PreH40 |
     rewrite PreH34; exact PreH20 | exact PreH27 | exact PreH17 |
     exact PreH16 | exact PreH41].
Qed.

Lemma proof_of_solver_entail_wit_11_1_split_goal_3 : solver_entail_wit_11_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(
    rewrite Zlength_replace_Znth__solver_traversal_steps; exact PreH35).
  pose proof (PreH37 e ltac:(lia)) as [[Hto _] _].
  assert (Hrange : 0 <= Znth q (order_data +:: Znth e to_data 0) 0 < nv).
  { destruct (Z_lt_ge_dec q top).
    - rewrite app_Znth1 by lia. apply PreH36. lia.
    - assert (q=top) by lia. subst q. rewrite app_Znth2 by lia.
      rewrite PreH34, Z.sub_diag, Znth0_cons. exact Hto. }
  split; [exact Hrange|].
  destruct (Z.eq_dec (Znth q (order_data +:: Znth e to_data 0) 0) (Znth e to_data 0)) as [Heq|Hneq].
  - rewrite Heq, Znth_replace_Znth_Same by lia. exists v. repeat split; try reflexivity; lia.
  - rewrite Znth_replace_Znth_Diff by lia.
    destruct (Z_lt_ge_dec q top).
    + rewrite app_Znth1 by lia. apply PreH36. lia.
    + assert (q=top) by lia. subst q.
      rewrite app_Znth2 in Hneq by lia.
      rewrite PreH34, Z.sub_diag, Znth0_cons in Hneq. contradiction.
Qed.

Lemma proof_of_solver_entail_wit_11_1_split_goal_4 : solver_entail_wit_11_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto); try tauto; try (repeat split; eauto; try lia).
  rewrite Zlength_replace_Znth. exact PreH35.
Qed.

Lemma proof_of_solver_entail_wit_11_1_split_goal_5 : solver_entail_wit_11_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(
    rewrite Zlength_app, Zlength_cons, Zlength_nil, PreH34; lia).
Qed.

Lemma proof_of_solver_entail_wit_11_1_split_goal_6 : solver_entail_wit_11_1_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto); try tauto; try (repeat split; eauto; try lia).
  pose proof (PreH37 e ltac:(lia)) as [[Hto _] _].
  assert (Hvneq : v <> Znth e to_data 0).
  { destruct PreH41 as [_ [_ [_ [_ [Hslot [_ [Hfresh _]]]]]]].
    assert (Hs : AdjacencySlot head_data next_data v e) by tauto.
    specialize (Hfresh e Hs ltac:(unfold clos_refl_trans; sets_unfold; exists 0%nat; simpl; sets_unfold; reflexivity) PreH16).
    intro Heq. apply Hfresh. rewrite <- Heq, PreH27.
    apply Znth_In__solver_traversal_finish. rewrite PreH34. lia. }
  rewrite Znth_replace_Znth_Diff by lia. exact PreH28.
Qed.

Lemma proof_of_solver_entail_wit_11_1_split_goal_7 : solver_entail_wit_11_1_split_goal_7.
Proof.
  LLM_pre_process ltac:(
    rewrite Znth_app_left__solver_traversal_steps;
    [exact PreH27 | rewrite PreH34; lia]).
Qed.











Lemma proof_of_solver_entail_wit_11_1 : solver_entail_wit_11_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_11_1_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_11_1_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_11_1_split_goal_3.
  - Goal_apply proof_of_solver_entail_wit_11_1_split_goal_4.
  - Goal_apply proof_of_solver_entail_wit_11_1_split_goal_5.
  - Goal_apply proof_of_solver_entail_wit_11_1_split_goal_6.
  - Goal_apply proof_of_solver_entail_wit_11_1_split_goal_7.
Qed.

Lemma proof_of_solver_entail_wit_11_2_split_goal_1 : solver_entail_wit_11_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  assert (Hdefault : Znth e next_data 0 = Znth e next_data (-1)).
  { apply Znth_default_irrelevant__solver_traversal_steps.
    rewrite PreH18. lia. }
  rewrite Hdefault in *.
  rewrite <- PreH19.
  eapply traversal_adj_parent_next_length__solver_traversal_steps;
    [exact PreH23 | exact PreH25 | rewrite PreH19; exact PreH5 | exact PreH12 |
     exact PreH2 | exact PreH1 | exact PreH26 | tauto | tauto].
Qed.

Lemma proof_of_solver_entail_wit_11_2_split_goal_2 : solver_entail_wit_11_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  assert (Hdefault : Znth e next_data 0 = Znth e next_data (-1)).
  { apply Znth_default_irrelevant__solver_traversal_steps.
    rewrite PreH18. lia. }
  rewrite Hdefault.
  eapply traversal_adj_advance_parent__solver_traversal_steps;
    [exact PreH23 | exact PreH25 | rewrite PreH19; exact PreH5 |
     exact PreH12 | exact PreH2 | exact PreH1 | exact PreH26].
Qed.

Lemma proof_of_solver_entail_wit_11_2 : solver_entail_wit_11_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_11_2_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_11_2_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_12 : solver_entail_wit_12.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hfinished : i = Zlength order_data) by lia.
  destruct (traversal_complete_rooted_order__solver_traversal_finish
    nv kv edges i order_data parent_cells PreH14 Hfinished (proj1 PreH17))
    as [parent_data [Horder [Hcells [Hroot Hbounds]]]].
  assert (Htop : top = nv) by lia.
  assert (Hparent : Zlength parent_data = nv) by (exact (proj1 (proj2 Hroot))).
  pose proof (search_state_initial__solver_traversal_finish nv kv edges PreH14) as Hsearch.
  pose proof PreH14 as Hpre_bounds.
  destruct Hpre_bounds as [[Hk Hkn] [Hn Hrest]].
  Exists head_p to_p next_p parent_p order_p size_p head_data to_data next_data parent_data order_data.
  rewrite Htop, Hcells.
  sep_apply (IntArray.mixed_full_to_full parent_p nv parent_data).
  rewrite IntArray.undef_seg_empty.
  sep_apply (IntArray.seg_to_full order_p 0 nv order_data).
  replace (order_p + 0 * sizeof(INT)) with order_p by lia.
  replace (nv - 0) with nv by lia.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; assumption.
Qed.

Lemma proof_of_solver_entail_wit_13_split_goal_1 : solver_entail_wit_13_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold SearchState in PreH14; tauto.
Qed.

Lemma proof_of_solver_entail_wit_13_split_goal_2 : solver_entail_wit_13_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold SearchState in PreH14; tauto.
Qed.

Lemma proof_of_solver_entail_wit_13_split_goal_3 : solver_entail_wit_13_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold SearchState in PreH14; tauto.
Qed.

Lemma proof_of_solver_entail_wit_13_split_goal_4 : solver_entail_wit_13_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold SearchState in PreH14; tauto.
Qed.

Lemma proof_of_solver_entail_wit_13_split_goal_5 : solver_entail_wit_13_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold SearchState in PreH14; tauto.
Qed.

Lemma proof_of_solver_entail_wit_13_split_goal_6 : solver_entail_wit_13_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold SearchState in PreH14; tauto.
Qed.













Lemma proof_of_solver_entail_wit_13 : solver_entail_wit_13.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_13_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_13_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_13_split_goal_3.
  - Goal_apply proof_of_solver_entail_wit_13_split_goal_4.
  - Goal_apply proof_of_solver_entail_wit_13_split_goal_5.
  - Goal_apply proof_of_solver_entail_wit_13_split_goal_6.
Qed.

Lemma proof_of_solver_entail_wit_14_1_split_goal_1 : solver_entail_wit_14_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (midpoint_bounds__solver_search_transitions lo hi ltac:(lia) ltac:(lia)) as Hmid.
  match goal with H : (?r <> 0 <-> ThresholdFeasible _ _ _ _) |- _ =>
    assert (Hfeas : ThresholdFeasible nv kv edges ((lo + hi) ÷ 2)) by (apply H; lia)
  end.
  destruct Hfeas as [opt2 [Hspec2 Hfeas]].
  match goal with H : SearchState _ _ _ _ _ _ |- _ =>
    destruct H as [Hlo [Hhi [Hans [opt [Hspec [Hopt [Hbest Hinterval]]]]]]]
  end.
  pose proof (spec_unique__solver_search_transitions nv kv edges opt opt2 Hspec Hspec2) as Heq.
  subst opt2.
  unfold SearchState.
  split; [lia|]. split; [lia|]. split; [lia|].
  exists opt. split; [exact Hspec|]. split; [lia|]. split; [lia|].
  destruct (Z.eq_dec ((lo + hi) ÷ 2) opt) as [Heq | Hneq].
  - right. lia.
  - left. destruct Hinterval as [Hinterval | Hinterval]; lia.
Qed.

Lemma proof_of_solver_entail_wit_14_1_split_goal_2 : solver_entail_wit_14_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (midpoint_bounds__solver_search_transitions lo hi ltac:(lia) ltac:(lia)) as Hmid.
  lia.
Qed.

Lemma proof_of_solver_entail_wit_14_1_split_goal_3 : solver_entail_wit_14_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (midpoint_bounds__solver_search_transitions lo hi ltac:(lia) ltac:(lia)) as Hmid.
  lia.
Qed.

Lemma proof_of_solver_entail_wit_14_1_split_goal_4 : solver_entail_wit_14_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (midpoint_bounds__solver_search_transitions lo hi ltac:(lia) ltac:(lia)) as Hmid.
  lia.
Qed.

Lemma proof_of_solver_entail_wit_14_1_split_goal_5 : solver_entail_wit_14_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (midpoint_bounds__solver_search_transitions lo hi ltac:(lia) ltac:(lia)) as Hmid.
  lia.
Qed.

Lemma proof_of_solver_entail_wit_14_1 : solver_entail_wit_14_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_14_1_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_14_1_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_14_1_split_goal_3.
  - Goal_apply proof_of_solver_entail_wit_14_1_split_goal_4.
  - Goal_apply proof_of_solver_entail_wit_14_1_split_goal_5.
Qed.

Lemma proof_of_solver_entail_wit_14_2_split_goal_1 : solver_entail_wit_14_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (midpoint_bounds__solver_search_transitions lo hi ltac:(lia) ltac:(lia)) as Hmid.
  assert (Hnot : ~ ThresholdFeasible nv kv edges ((lo + hi) ÷ 2)).
  { intro Hfeas. match goal with H : (?r <> 0 <-> ThresholdFeasible _ _ _ _) |- _ => apply H in Hfeas end. lia. }
  match goal with H : SearchState _ _ _ _ _ _ |- _ =>
    destruct H as [Hlo [Hhi [Hans [opt [Hspec [Hopt [Hbest Hinterval]]]]]]]
  end.
  assert (Hlt : opt < (lo + hi) ÷ 2).
  { destruct (Z_lt_ge_dec opt ((lo + hi) ÷ 2)); [assumption|].
    exfalso. apply Hnot. exists opt. split; [exact Hspec|lia]. }
  unfold SearchState.
  split; [lia|]. split; [lia|]. split; [lia|].
  exists opt. split; [exact Hspec|]. split; [lia|]. split; [lia|].
  destruct Hinterval as [Hinterval | Hinterval].
  - left. lia.
  - right. exact Hinterval.
Qed.

Lemma proof_of_solver_entail_wit_14_2_split_goal_2 : solver_entail_wit_14_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (midpoint_bounds__solver_search_transitions lo hi ltac:(lia) ltac:(lia)) as Hmid.
  lia.
Qed.

Lemma proof_of_solver_entail_wit_14_2_split_goal_3 : solver_entail_wit_14_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (midpoint_bounds__solver_search_transitions lo hi ltac:(lia) ltac:(lia)) as Hmid.
  lia.
Qed.

Lemma proof_of_solver_entail_wit_14_2 : solver_entail_wit_14_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_14_2_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_14_2_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_14_2_split_goal_3.
Qed.

Lemma proof_of_solver_entail_wit_15_split_goal_1 : solver_entail_wit_15_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply search_state_closed_spec__solver_finalization; eauto; lia.
Qed.

Lemma proof_of_solver_entail_wit_15 : solver_entail_wit_15.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_entail_wit_15_split_goal_1.
Qed.

Lemma proof_of_solver_return_wit_1_split_goal_spatial : solver_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with H : Pre ?n ?k ?es |- _ =>
    pose proof (proj1 (proj2 (proj2 H))) as Hlen
  end.
  rewrite Hlen.
  cancel.
Qed.

Lemma proof_of_solver_return_wit_1 : solver_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_return_wit_1_split_goal_spatial.
Qed.

Lemma proof_of_solver_partial_solve_wit_29_pure_split_goal_1 : solver_partial_solve_wit_29_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: pose proof (midpoint_bounds__solver_search_transitions lo hi ltac:(lia) ltac:(lia)); lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_29_pure_split_goal_2 : solver_partial_solve_wit_29_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: pose proof (midpoint_bounds__solver_search_transitions lo hi ltac:(lia) ltac:(lia)); lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_29_pure_split_goal_3 : solver_partial_solve_wit_29_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: unfold Pre in PreH29; tauto.
Qed.

Lemma proof_of_solver_partial_solve_wit_29_pure_split_goal_4 : solver_partial_solve_wit_29_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: unfold Pre in PreH29; tauto.
Qed.

Lemma proof_of_solver_partial_solve_wit_29_pure_split_goal_5 : solver_partial_solve_wit_29_pure_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: unfold Pre in PreH29; tauto.
Qed.











Lemma proof_of_solver_partial_solve_wit_29_pure : solver_partial_solve_wit_29_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_29_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_29_pure_split_goal_2.
  - Goal_apply proof_of_solver_partial_solve_wit_29_pure_split_goal_3.
  - Goal_apply proof_of_solver_partial_solve_wit_29_pure_split_goal_4.
  - Goal_apply proof_of_solver_partial_solve_wit_29_pure_split_goal_5.
Qed.

Lemma proof_of_solver_partial_solve_wit_31_pure_split_goal_1 : solver_partial_solve_wit_31_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with H : Pre _ _ _ |- _ => pose proof (proj1 H) as Hbounds end.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_31_pure : solver_partial_solve_wit_31_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_partial_solve_wit_31_pure_split_goal_1.
Qed.

Lemma proof_of_solver_partial_solve_wit_32_pure_split_goal_1 : solver_partial_solve_wit_32_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with H : Pre _ _ _ |- _ => pose proof (proj1 H) as Hbounds end.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_32_pure : solver_partial_solve_wit_32_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_partial_solve_wit_32_pure_split_goal_1.
Qed.

