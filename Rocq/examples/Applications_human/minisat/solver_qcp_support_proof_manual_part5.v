From SimpleC.EE.Applications_human.minisat Require Import solver_qcp_support_c_program.
From SimpleC.Verification Require Import VCPrelude.
From Stdlib Require Import Reals.
Local Open Scope R_scope.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.minisat.solver_qcp_lib.
Local Open Scope sac.

Require Export SimpleC.EE.Applications_human.minisat.solver_qcp_proof_common.
Require Import SimpleC.EE.Applications_human.minisat.solver_qcp_support_goal.
Require Import SimpleC.EE.Applications_human.minisat.solver_qcp_proof_automation.

Lemma proof_of_act_clause_rescale_partial_solve_wit_7_pure : act_clause_rescale_partial_solve_wit_7_pure.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 msat_entailer_with ltac:(apply Zlength_nonneg).
Qed.


Lemma proof_of_clause_cmp_return_wit_5 : clause_cmp_return_wit_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  msat_clause_cmp_alias_stop y x x_activity db activities x_words
    learnt_cmp_result_stop_alias_header_first__clause_cmp.
Qed.


Lemma proof_of_clause_cmp_return_wit_7 : clause_cmp_return_wit_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  bind_fact ( retval <= 2 ) as H_retval.
  bind_fact ( retval = clause_hdr_word msat_true (Zlength x_words) ÷ 2 ) as H_retval_2.
  bind_fact ( 0 < x ) as H_x_pre.
  bind_fact ( x % 2 = 0 ) as H_x_pre_2.
  bind_fact ( 0 < y ) as H_y_pre.
  bind_fact ( y % 2 = 0 ) as H_y_pre_2.
  bind_fact ( msat_fp32_nonnegative x_activity ) as H_msat_fp32_nonnegative.
  bind_fact ( msat_fp32_nonnegative y_activity ) as H_msat_fp32_nonnegative_2.
  pose proof (clause_hdr_word_quot2__clause_cmp true (Zlength x_words)
    (Zlength_nonneg x_words)) as Hxlen0.
  unfold msat_true in H_retval_2.
  assert (Hxshort : Zlength x_words <= 2).
  { rewrite <- Hxlen0, <- H_retval_2. exact H_retval. }
  assert (Hxmod : x mod 2 = 0).
  { apply rem_two_mod_two__clause_cmp. exact H_x_pre_2. }
  assert (Hymod : y mod 2 = 0).
  { apply rem_two_mod_two__clause_cmp. exact H_y_pre_2. }
  unfold msat_true.
  pose proof (learnt_cmp_result_stop_two_xy_headers__clause_cmp
    db activities x x_words x_activity
    y y_words y_activity
    H_x_pre Hxmod H_msat_fp32_nonnegative H_y_pre Hymod H_msat_fp32_nonnegative_2
    (or_introl Hxshort))
    as Hresult.
  sep_apply Hresult.
  cancel.
Qed.


Lemma proof_of_clause_new_which_implies_wit_8 : clause_new_which_implies_wit_8.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 unfold clause_new_transaction_rest_at_gen.
 cancel.
 cancel.
Qed.


Lemma proof_of_order_select_entail_wit_9 : order_select_entail_wit_9.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Intros.
  bind_fact ( Zlength (sublist 0 (retval_2 - 1) heap_now) = retval_2 - 1 ) as H_Zlength.
  bind_fact ( order_select_loop_inv n heap0 heap_now orderpos_now assigns0 trail0 qhead ) as H_order_select_loop_inv.
  prop_apply_p (DoubleArray.seg_Zlength activity_ptr 0 n activity0).
  Intros_p Hactivity_len.
  assert (Hn : 0 < n) by lia.
  assert (Hsift :
    order_select_sift_inv n (Znth 0 heap_now 0)
      (Znth (retval_2 - 1) heap_now 0) 0 heap0 heap_now
      (sublist 0 (retval_2 - 1) heap_now)
      (replace_Znth (Znth 0 heap_now 0) (-1) orderpos_now)
      assigns0 trail0 qhead).
  { eapply order_select_sift_inv_init__order_select.
    - exact H_order_select_loop_inv.
    - lia.
    - lia.
    - rewrite (Znth_indep heap_now 0 0 (-1)) by lia. reflexivity.
    - rewrite (Znth_indep heap_now (retval_2 - 1) 0 (-1)) by lia.
      reflexivity. }
  destruct (Z_le_gt_dec (retval_2 - 1) 1) as [Hsmall | Hmore].
  - assert (Hsize : retval_2 - 1 = 1) by lia.
    assert (Hone : Znth 1 (sublist 0 (retval_2 - 1) heap_now) 0 = 0).
    { apply Znth_zero_past_end__order_select. rewrite H_Zlength. lia. }
    assert (Htwo : Znth 2 (sublist 0 (retval_2 - 1) heap_now) 0 = 0).
    { apply Znth_zero_past_end__order_select. rewrite H_Zlength. lia. }
    msat_order_select_orp_left.
    msat_order_select_orp_left.
    Exists heap_now (sublist 0 (retval_2 - 1) heap_now) (replace_Znth (Znth 0 heap_now 0) (-1) orderpos_now) seed_value_now seed_shadow_now.
    replace (0 - 0) with 0 by lia.
    replace (retval_2 - 1 - 0) with (retval_2 - 1) by lia.
    sep_apply (IntArray.full_to_seg orderpos_ptr n
      (replace_Znth (Znth 0 heap_now 0) (-1) orderpos_now)).
    split_pure_spatial.
    + msat_cancel_sound; cancel.
    + split_pures; dump_pre_spatial; solve [auto | lia].
  - destruct (Z_le_gt_dec (retval_2 - 1) 2) as [Htwo_children | Hlarge].
    + assert (Hsize : retval_2 - 1 = 2) by lia.
      assert (Hchild_range :
        0 <= Znth 1 (sublist 0 (retval_2 - 1) heap_now) 0 < n).
      { eapply order_select_sift_inv_cell_range__order_select.
        - exact Hsift.
        - rewrite H_Zlength. lia.
        - lia. }
      assert (Hpast : Znth 2 (sublist 0 (retval_2 - 1) heap_now) 0 = 0).
      { apply Znth_zero_past_end__order_select. rewrite H_Zlength. lia. }
      msat_order_select_orp_left.
      msat_order_select_orp_right.
      Exists heap_now (sublist 0 (retval_2 - 1) heap_now) (replace_Znth (Znth 0 heap_now 0) (-1) orderpos_now) seed_value_now seed_shadow_now.
      replace (0 - 0) with 0 by lia.
      replace (1 - 0) with 1 by lia.
      replace (retval_2 - 1 - 0) with (retval_2 - 1) by lia.
      sep_apply (IntArray.full_to_seg orderpos_ptr n
        (replace_Znth (Znth 0 heap_now 0) (-1) orderpos_now)).
      sep_apply_l_atomic
        (DoubleArray.seg_split_to_missing_i activity_ptr 0
          (Znth 1 (sublist 0 (retval_2 - 1) heap_now) 0) n activity0
          msat_fp64_zero).
      * dump_pre_spatial. exact Hchild_range.
      * unfold double_Znth.
        split_pure_spatial.
        -- msat_cancel_sound; cancel.
        -- split_pures; dump_pre_spatial; solve [auto | lia].
    + assert (Hchild1_range :
        0 <= Znth 1 (sublist 0 (retval_2 - 1) heap_now) 0 < n).
      { eapply order_select_sift_inv_cell_range__order_select.
        - exact Hsift.
        - rewrite H_Zlength. lia.
        - lia. }
      assert (Hchild2_range :
        0 <= Znth 2 (sublist 0 (retval_2 - 1) heap_now) 0 < n).
      { eapply order_select_sift_inv_cell_range__order_select.
        - exact Hsift.
        - rewrite H_Zlength. lia.
        - lia. }
      assert (Hchildren_neq :
        Znth 1 (sublist 0 (retval_2 - 1) heap_now) 0 <>
        Znth 2 (sublist 0 (retval_2 - 1) heap_now) 0).
      { eapply order_select_sift_inv_cells_neq__order_select.
        - exact Hsift.
        - rewrite H_Zlength. lia.
        - rewrite H_Zlength. lia.
        - lia.
        - lia.
        - lia. }
      msat_order_select_orp_right.
      Exists heap_now (sublist 0 (retval_2 - 1) heap_now) (replace_Znth (Znth 0 heap_now 0) (-1) orderpos_now) seed_value_now seed_shadow_now.
      replace (0 - 0) with 0 by lia.
      replace (1 - 0) with 1 by lia.
      replace (1 + 1 - 0) with 2 by lia.
      replace (retval_2 - 1 - 0) with (retval_2 - 1) by lia.
      replace
        (Znth 1 (sublist 0 (retval_2 - 1) heap_now) 0 - 0)
        with (Znth 1 (sublist 0 (retval_2 - 1) heap_now) 0) by lia.
      replace
        (Znth 2 (sublist 0 (retval_2 - 1) heap_now) 0 - 0)
        with (Znth 2 (sublist 0 (retval_2 - 1) heap_now) 0) by lia.
      sep_apply (IntArray.full_to_seg orderpos_ptr n
        (replace_Znth (Znth 0 heap_now 0) (-1) orderpos_now)).
      sep_apply
        (double_array_seg_split_to_missing2__order_select activity_ptr
          (Znth 1 (sublist 0 (retval_2 - 1) heap_now) 0)
          (Znth 2 (sublist 0 (retval_2 - 1) heap_now) 0)
          n activity0 Hchild1_range Hchild2_range Hchildren_neq).
      split_pure_spatial.
      * msat_cancel_sound; cancel.
      * split_pures; dump_pre_spatial; solve [auto | lia].
Qed.



Lemma proof_of_order_select_entail_wit_12_3 : order_select_entail_wit_12_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Left. Right.
  msat_order_select_sift_capacity s heap cap.
Qed.



Lemma proof_of_order_select_return_wit_6 : order_select_return_wit_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  bind_fact ( Znth (Znth (0 - 0) heap_now 0 - 0) assigns0 0 = 0 ) as H_Znth.
  bind_fact ( order_select_loop_inv n heap0 heap_now orderpos_now assigns0 trail0 qhead ) as H_order_select_loop_inv.
  replace (0 - 0) with 0 in * by lia.
  replace (Znth 0 heap_now 0 - 0)
    with (Znth 0 heap_now 0) in * by lia.
  assert (Hzero : retval_2 - 1 = 0) by lia.
  rewrite Hzero in *.
  change (sublist 0 0 heap_now) with (@nil Z) in *.
  pose proof (order_select_singleton_post__order_select
    n heap0 heap_now orderpos_now assigns0 trail0 qhead
    H_order_select_loop_inv ltac:(lia) H_Znth) as Hpost.
  sep_apply_l_atomic (IntArray.full_to_seg orderpos_ptr n
    (replace_Znth (Znth 0 heap_now 0) (-1) orderpos_now)).
  sep_apply (Veci.rep_ptr_rep &( s # struct "solver_t" ->ₛ "order") heap (@nil Z)).
  Exists (@nil Z) (replace_Znth (Znth 0 heap_now 0) (-1) orderpos_now) seed_value_now seed_shadow_now.
  msat_manual_entailer_with ltac:(lia).
Qed.



Lemma proof_of_order_update_entail_wit_4_split_goal_1 : order_update_entail_wit_4_split_goal_1.
Abort.


Lemma proof_of_order_update_entail_wit_4_split_goal_2 : order_update_entail_wit_4_split_goal_2.
Abort.


Lemma proof_of_order_update_entail_wit_4 : order_update_entail_wit_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (store_int_range (&("v")) v).
  Intros.
  prop_apply_p (store_int_range (&("x")) x).
  Intros.
  rewrite Znth_replace_Znth_Same by lia; LLM_pre_process ltac:(lia || int_auto).
  change Int.min_signed with (-2147483648) in H.
  change Int.max_signed with 2147483647 in H.
  change Int.min_signed with (-2147483648) in H0.
  change Int.max_signed with 2147483647 in H0.
  split_pure_spatial; [cancel |].
  split_pures; dump_pre_spatial; first [assumption | reflexivity | lia].
Qed.



Lemma proof_of_solver_reducedb_partial_solve_wit_7_pure : solver_reducedb_partial_solve_wit_7_pure.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  bind_fact (msolver_inv n F A_arr A_inst M0) as H_msolver_inv.
  split_pures; dump_pre_spatial; try solve [auto | lia].
  - apply MSatFloatFacts.fp64_count_limit_of_div.
    + split; lia.
    + exact (msi_cla_inc_nonnegative H_msolver_inv).
Qed.


Lemma proof_of_solver_reducedb_safety_wit_2 : solver_reducedb_safety_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.


Lemma proof_of_solver_reducedb_which_implies_wit_2 : solver_reducedb_which_implies_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  bind_fact ( Permutation (db_words (ms_learnt M0)) words_sorted ) as H_Permutation.
  bind_fact ( msat_fp64_count_limit (Zlength (db_words (ms_learnt M0))) extra_lim ) as H_msat_fp64_count_limit.
  set (db := ms_learnt M0).
  assert (Hsym : Permutation words_sorted (map fst db)).
  { unfold db, db_words. apply Permutation_sym. exact H_Permutation. }
  destruct (@Permutation_map_inv (Z * clause_obj) Z fst words_sorted db Hsym)
    as [db_sorted [Hwords Hdb]].
  pose proof msat_clause_db_rep_perm as Hdbrep_gen.
  specialize (Hdbrep_gen _ _ Hdb).
  assert (Hlen : Zlength (db_words db) = Zlength words_sorted).
  { unfold db, db_words. rewrite !Zlength_correct.
    exact (f_equal Z.of_nat (Permutation_length H_Permutation)). }
  assert (Hwordsperm : Permutation (db_words db) (db_words db_sorted)).
  { unfold db_words. apply Permutation_map. exact Hdb. }
  assert (Hcomp : db_compaction_inv
      (msolver_reorder_learnts M0 db_sorted) words_sorted 0 0).
  { unfold db_compaction_inv, msolver_reorder_learnts,
      msolver_propagation_overlay, msolver_propagation_update. cbn.
    assert (Hnonneg : 0 <= Zlength words_sorted) by apply Zlength_nonneg.
    repeat split; try lia; try exact Hnonneg.
    unfold db_words.
    replace (sublist 0 0 words_sorted) with (@nil Z) by reflexivity.
    cbn. rewrite Zlength_correct.
    replace (Z.to_nat (Z.of_nat (length words_sorted))) with
      (length words_sorted) by lia.
    rewrite firstn_all. symmetry. exact Hwords.
  }
  assert (Hlimit : msat_fp64_count_limit (Zlength words_sorted) extra_lim).
  { unfold msat_fp64_count_limit in *. intro Hpositive.
    apply H_msat_fp64_count_limit. change (0 < Zlength (db_words db)).
    rewrite Hlen. exact Hpositive. }
  assert (Hbase_sorted : minisat_base_watch_completed M0 ->
      minisat_base_watch_completed (msolver_reorder_learnts M0 db_sorted)).
  { apply minisat_base_watch_completed_reorder_learnts__api_reentry.
    exact Hdb. }
  Exists db_sorted (msolver_reorder_learnts M0 db_sorted).
  split_pure_spatial.
  - sep_apply Hdbrep_gen.
    cbn. cancel.
  - split_pures; dump_pre_spatial;
      solve [auto | int_auto | apply msolver_inv_reorder_learnts__reducedb; assumption].
Qed.



Lemma proof_of_solver_reducedb_which_implies_wit_5 : solver_reducedb_which_implies_wit_5.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  bind_fact ( msolver_inv n F A_arr A_inst Mcur ) as H_msolver_inv.
  bind_fact ( msat_fp32_nonnegative activity_now ) as H_msat_fp32_nonnegative.
  bind_fact ( db_compaction_inv Mcur words i j ) as H_db_compaction_inv.
  unfold clause_db_pair_remainder.
  Split.
  - Intros co pre post.
    match goal with
    | Hdb : db_nil = _ ++ _ :: _ /\ _ |- _ => destruct Hdb as [Hbad _]
    end.
    unfold db_nil in Hbad.
    destruct pre; discriminate.
  - Intros co pre post.
    match goal with
    | Hdb : ms_learnt Mcur = _ ++ _ :: _ /\ _ |- _ =>
        destruct Hdb as [Hlearn [Hlits Hlearnt]]
    end.
    assert (Hcin : In (Znth (i - 0) words 0, co) (msolver_db Mcur)).
    { unfold msolver_db. rewrite Hlearn. apply in_or_app. right.
      apply in_or_app. right. left. reflexivity. }
    unfold db_nil. rewrite clause_db_rep_nil.
    sep_apply (msat_clause_fields_to_rep n (msolver_db Mcur)
      (Znth (i - 0) words 0) co lits_now activity_now
      (msi_db_wf H_msolver_inv) Hcin Hlits Hlearnt H_msat_fp32_nonnegative).
    rewrite Hlearn.
    split_pure_spatial.
    + sep_apply_r_atomic (clause_db_rep_app_intro pre ((Znth (i - 0) words 0, co) :: post)).
      rewrite clause_db_rep_cons. cbn [fst snd].
      cancel (MiniSatClause.rep (Znth (i - 0) words 0) (co_learnt co) (co_lits co)).
      cancel.
    + split_pures.
      * dump_pre_spatial. assumption.
      * dump_pre_spatial.
        unfold db_compaction_inv in H_db_compaction_inv |- *.
        destruct H_db_compaction_inv as [Hj0 [Hji [Hil Hmap]]].
        rewrite Zlength_replace_Znth.
        replace (i - 0) with i by lia.
        split; [lia |]. split; [lia |]. split; [lia |].
        rewrite Hmap. apply msat_db_compaction_shift; lia.
      * dump_pre_spatial. rewrite Zlength_replace_Znth. assumption.
      * dump_pre_spatial. lia.
      * dump_pre_spatial. lia.
      * dump_pre_spatial. lia.
Qed.
