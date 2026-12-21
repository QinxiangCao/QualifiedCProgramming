From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.LiteOS Require Import OsAdd2SortLink_goal.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.sortlink.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.dll.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.tick_backup.
Local Open Scope sac.

#[local] Existing Instance OsAdd2SortLink_c_program.ProgramCEnv.

Lemma proof_of_OsAdd2SortLink_partial_solve_wit_2_pure_split_goal_1 :
    OsAdd2SortLink_partial_solve_wit_2_pure_split_goal_1.
Proof.
    LLM_pre_process ltac:(int_auto).
    intros.
    assert (unsigned_last_nbits (waitTicks * g) 64 = waitTicks * g) as Hbits1 by
      (pose proof (unsigned_last_nbits_eq (waitTicks * g) 64) as Hbits1_eq;
       rewrite Hbits1_eq; lia).
    rewrite Hbits1.
    assert (unsigned_last_nbits (startTime + waitTicks * g ÷ 100) 64 =
      startTime + waitTicks * g ÷ 100) as Hbits2 by
      (pose proof (unsigned_last_nbits_eq (startTime + waitTicks * g ÷ 100) 64) as Hbits2_eq;
       rewrite Hbits2_eq; lia).
    rewrite Hbits2.
    dump_pre_spatial.
    reflexivity.
Qed.

Lemma proof_of_OsAdd2SortLink_partial_solve_wit_2_pure : OsAdd2SortLink_partial_solve_wit_2_pure.
Proof.
    aggressive_pre_process.
    Goal_apply proof_of_OsAdd2SortLink_partial_solve_wit_2_pure_split_goal_1.
Qed.

Lemma proof_of_OsAdd2SortLink_which_implies_wit_1_split_goal_spatial :
    OsAdd2SortLink_which_implies_wit_1_split_goal_spatial.
Proof.
    LLM_pre_process ltac:(int_auto).
    intros.
    unfold storesortedLinkTaskNode.
    Intros y.
    rewrite !eval_addr_expr_spec in H.
    cbn in H.
    assert (node = y) by lia.
    subst y.
    repeat rewrite eval_addr_expr_spec. cbn.
    cancel.
Qed.

Lemma proof_of_OsAdd2SortLink_which_implies_wit_1 : OsAdd2SortLink_which_implies_wit_1.
Proof.
    aggressive_pre_process.
    Goal_apply proof_of_OsAdd2SortLink_which_implies_wit_1_split_goal_spatial.
Qed.

Lemma proof_of_OsAdd2SortLink_which_implies_wit_2_split_goal_spatial :
    OsAdd2SortLink_which_implies_wit_2_split_goal_spatial.
Proof.
    LLM_pre_process ltac:(int_auto).
    intros.
    subst node_responseTime.
    unfold storesortedLinkTaskNode.
    Exists node.
    repeat rewrite eval_addr_expr_spec. cbn.
    split_pure_spatial.
    - cancel.
    - dump_pre_spatial.
      reflexivity.
Qed.

Lemma proof_of_OsAdd2SortLink_which_implies_wit_2 : OsAdd2SortLink_which_implies_wit_2.
Proof.
    aggressive_pre_process.
    Goal_apply proof_of_OsAdd2SortLink_which_implies_wit_2_split_goal_spatial.
Qed.

Lemma proof_of_OsAddNode2SortLink_highSpec_entail_taskSpec : OsAddNode2SortLink_highSpec_entail_taskSpec.
Proof. 
    unfold OsAddNode2SortLink_highSpec_entail_taskSpec.
    LLM_pre_process ltac:(int_auto).
    intros.
    Intros un pu.
    csimpl.
    simpl.
    unfold store_task_sorted_dll.
    Exists Z a t (fun (p : addr) (taskID : glob_vars_and_defs.TaskID) =>
    “ p = glob_vars_and_defs.task_sort_link sg taskID ” &&
    emp) l.
    Intros x.
    csimpl.
    simpl.
    Exists un pu.
    rewrite H.
    unfold store_task_sorted_dll.
    rewrite H0.
    unfold glob_vars_and_defs.TaskID.
    csimpl.
    cancel.
    unfold storesortedLinkTaskNode.
    Intros y.
    unfold task_store.
    rewrite !eval_addr_expr_spec in H1.
    cbn in H1.
    assert (sortList = y) as Hbase by lia.
    rewrite Hbase.
    unfold storesortedLinkNode.
    Exists y.
    csimpl.
    simpl.
    cancel.
    Intros_p H2.
    split_pure_spatial.
    - cancel.
      repeat rewrite eval_addr_expr_spec. cbn. repeat progress cancel.
      rewrite <- derivable1_wand_sepcon_adjoint.
      Intros l1_2 l2_2.
      Exists l1_2 l2_2.
      Exists x.
      rewrite H0.
      csimpl.
      andp_lift (“ l = l1_2 ++ l2_2 ”).
      split_pure_spatial.
      + repeat rewrite eval_addr_expr_spec. cbn. cancel.
      + split_pures.
        * dump_pre_spatial.
          assumption.
        * dump_pre_spatial.
          reflexivity.
    - split_pures.
      + dump_pre_spatial.
        reflexivity.
      + dump_pre_spatial.
        assumption.
Qed. 
