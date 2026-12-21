From SimpleC.EE.Applications_human.minisat Require Import solver_qcp_support_c_program.
From SimpleC.Verification Require Import VCPrelude.
Require Import Coq.Reals.Reals.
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

Lemma proof_of_order_update_which_implies_wit_1 : order_update_which_implies_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  bind_fact ( order_update_pre n v heap0 orderpos0 ) as H_order_update_pre.
  pose proof H_order_update_pre as Hpre.
  unfold order_update_pre, order_heap_wf in Hpre.
  destruct Hpre as (Hwf & Hv & Hpresent).
  destruct (heap_wf_lookup n
    {| mh_heap := heap0; mh_orderpos := orderpos0 |}
    v Hwf Hv Hpresent) as [Hidx Hback].
  assert (Hback0 : Znth (Znth v orderpos0 (-1)) heap0 0 = v).
  { rewrite (Znth_indep heap0 (Znth v orderpos0 (-1)) 0 (-1))
      by exact Hidx.
    exact Hback. }
  assert (Hval0 : 0 <= Znth (Znth v orderpos0 (-1)) heap0 0 < n).
  { rewrite Hback0. exact Hv. }
  msat_manual_entailer_with ltac:(int_auto).
Qed.


Lemma proof_of_selectionsort_entail_wit_3_2_split_goal_1 : selectionsort_entail_wit_3_2_split_goal_1.
Abort.


Lemma proof_of_selectionsort_entail_wit_3_2 : selectionsort_entail_wit_3_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold selectionsort_inner_inv, learnt_cmp_result in *.
  Exists current.
  msat_manual_entailer_with ltac:(int_auto).
Qed.


Lemma proof_of_solver_reducedb_entail_wit_2_3 : solver_reducedb_entail_wit_2_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hlenr : Zlength (replace_Znth j (Znth (i - 0) words 0) words) = Zlength words)
    by apply Zlength_replace_Znth.
  sep_apply_l_atomic (PtrArray.full_to_seg learnts (Zlength words)
    (replace_Znth j (Znth (i - 0) words 0) words)).
  rewrite <- Hlenr.
  sep_apply (Vecp.rep_ptr_intro &(s # struct "solver_t" ->ₛ "learnts") learnts (replace_Znth j (Znth (i - 0) words 0) words) cap _ _ _ eq_refl eq_refl eq_refl).
  2: { pose proof (Zlength_nonneg words); first [lia | vec_buf_solve]. }
  2: { pose proof (Zlength_nonneg words); first [lia | vec_buf_solve]. }
  2: { pose proof (Zlength_nonneg words); first [lia | vec_buf_solve]. }
  msat_reducedb_open_state.
  Exists Mcur (replace_Znth j (Znth (i - 0) words 0) words).
  split_pure_spatial.
  - cancel (clause_db_rep (ms_learnt Mcur)).
    cancel.
  - split_pures; dump_pre_spatial.
    + unfold db_compaction_step.
      repeat split; auto.
    + tauto.
Qed.



Lemma proof_of_solver_reducedb_entail_wit_5_4 : solver_reducedb_entail_wit_5_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (PtrArray.full_to_seg learnts (Zlength words)
    (replace_Znth j (Znth (i - 0) words 0) words)).
  rewrite <- (Zlength_replace_Znth words j (Znth (i - 0) words 0)).
  sep_apply (Vecp.rep_ptr_intro &(s # struct "solver_t" ->ₛ "learnts") learnts (replace_Znth j (Znth (i - 0) words 0) words) cap _ _ _ eq_refl eq_refl eq_refl).
  2: { rewrite ?Zlength_replace_Znth; first [lia | vec_buf_solve]. }
  2: { rewrite ?Zlength_replace_Znth; first [lia | vec_buf_solve]. }
  2: { rewrite ?Zlength_replace_Znth; first [lia | vec_buf_solve]. }
  msat_reducedb_open_state.
  Exists Mcur (replace_Znth j (Znth (i - 0) words 0) words).
  split_pure_spatial.
  - cancel (clause_db_rep (ms_learnt Mcur)).
    cancel.
  - split_pures; dump_pre_spatial.
    + unfold db_compaction_step.
      repeat split; auto.
    + repeat match goal with |- _ /\ _ => split end.
      all: solve [auto | lia | tauto].
Qed.



Lemma proof_of_solver_reducedb_partial_solve_wit_28_pure : solver_reducedb_partial_solve_wit_28_pure.
Proof.
 msat_reducedb_state_pure.
Qed.


Lemma proof_of_solver_reducedb_partial_solve_wit_49_pure : solver_reducedb_partial_solve_wit_49_pure.
Proof.
 msat_reducedb_state_pure.
Qed.


Lemma proof_of_sortrnd_entail_wit_1 : sortrnd_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst size.
  assert (Hinv : sortrnd_partition_inv srt_db srt_activities srt_origin srt_origin
                   (Zlength srt_origin) (Znth (retval - 0) srt_origin 0)
                   (-1) (Zlength srt_origin)).
  { replace (retval - 0) with retval by lia.
    eapply sortrnd_initial_partition__solve; eauto. }
  Exists srt_origin v2 z2.
  msat_manual_entailer_with ltac:(lia).
Qed.


Lemma proof_of_sortrnd_which_implies_wit_4 : sortrnd_which_implies_wit_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  bind_fact (sortrnd_split srt_db srt_origin current left right size i) as H_sortrnd_split.
  bind_fact (Permutation left left_after) as H_Permutation.
  bind_fact (Permutation right right_after) as H_Permutation_2.
  unfold sortrnd_split in H_sortrnd_split.
  destruct H_sortrnd_split as
    [Horigin [Hcurrent [Hcut [Happ [Hleft [Hright [Hleftdom Hrightdom]]]]]]].
  pose proof (Zlength_perm_eq _ _ _ H_Permutation) as Hleft_after.
  pose proof (Zlength_perm_eq _ _ _ H_Permutation_2) as Hright_after.
  assert (Hlen : Zlength (left_after ++ right_after) = size).
  { rewrite Zlength_app.
    lia. }
  assert (Hperm : Permutation srt_origin (left_after ++ right_after)).
  { eapply Permutation_trans.
    - exact Horigin.
    - rewrite Happ.
      apply Permutation_app; assumption. }
  sep_apply_l_atomic
    (PtrArray.seg_merge_to_seg array 0 i size left_after right_after).
  - dump_pre_spatial.
    lia.
  - Exists (left_after ++ right_after).
    msat_manual_entailer_with ltac:(lia).
Qed.









Lemma proof_of_act_var_bump_entail_wit_1_2_split_goal_1 : act_var_bump_entail_wit_1_2_split_goal_1.
Abort.


Lemma proof_of_act_var_bump_entail_wit_1_2 : act_var_bump_entail_wit_1_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists (replace_Znth (v - 0)
       (fp64_add (double_Znth (v - 0) activity0) var_inc0) activity0) var_inc0.
  rewrite Zlength_replace_Znth.
  msat_manual_entailer_with ltac:(lia).
Qed.


Lemma proof_of_clause_new_safety_wit_7 : clause_new_safety_wit_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  change (sizeof(INT)) with 4.
  replace ((begin + Zlength cn_words * 4 - begin) ÷ 4)
    with (Zlength cn_words) by lia.
  rewrite !Z.shiftl_mul_pow2 by lia.
  split_pures; dump_pre_spatial; lia.
Qed.


Lemma proof_of_clause_read_lit_return_wit_1 : clause_read_lit_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  bind_fact ( 0 <= c ) as H_c_pre.
  bind_fact ( tagged_word c ) as H_tagged_word.
  bind_fact ( 0 <= tag_lit c ) as H_tag_lit.
  bind_fact ( tag_lit c <= 2147483647 ) as H_tag_lit_2.
  pose proof
    (clause_read_lit_value__clause_is_lit
       c H_c_pre H_tagged_word H_tag_lit H_tag_lit_2) as Hread.
  msat_manual_entailer_with ltac:(lia).
Qed.




Lemma proof_of_clause_size_which_implies_wit_1 : clause_size_which_implies_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.


Lemma proof_of_order_select_entail_wit_4 : order_select_entail_wit_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  bind_fact (order_select_loop_inv n heap0 heap_now orderpos_now assigns0 trail0 qhead) as H_order_select_loop_inv.
  pose proof
    (order_select_loop_inv_cell_range__order_select
       n heap0 heap_now orderpos_now assigns0 trail0 qhead 0 H_order_select_loop_inv
       ltac:(lia)) as Hroot_range.
  msat_manual_entailer_with ltac:(lia).
Qed.


Lemma proof_of_order_select_entail_wit_10_3 : order_select_entail_wit_10_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  msat_order_select_orp_right.
  prop_rewrite (store_int_range (&(s # struct "solver_t" ->ₛ "size")) n).
  Intros.
  prop_rewrite (store_int_range (&("size")) size).
  Intros.
  prop_rewrite (store_int_range (&("next")) next).
  Intros.
  prop_rewrite (store_int_range (&("x")) x).
  Intros.
  change (INT_MIN <= n <= INT_MAX) in H.
  change (INT_MIN <= size <= INT_MAX) in H0.
  change (INT_MIN <= next <= INT_MAX) in H1.
  change (INT_MIN <= x <= INT_MAX) in H2.
  split_pure_spatial.
  - cancel.
  - split_pures.
    all: dump_pre_spatial.
    all: solve [assumption | lia | rewrite Znth_replace_Znth_Same by lia; lia].
Qed.
