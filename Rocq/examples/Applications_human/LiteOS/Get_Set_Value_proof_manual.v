From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.LiteOS Require Import Get_Set_Value_goal.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.sortlink.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.dll.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.tick_backup.
Local Open Scope sac.

#[local] Existing Instance Get_Set_Value_c_program.ProgramCEnv.

Lemma proof_of_GET_SORTLIST_VALUE_return_wit_1_split_goal_spatial :
    GET_SORTLIST_VALUE_return_wit_1_split_goal_spatial.
Proof.
    LLM_pre_process ltac:(int_auto).
    intros.
    unfold storesortedLinkNode.
    Exists sortList.
    split_pure_spatial.
    - cancel.
      repeat rewrite eval_addr_expr_spec.
      cbn. cancel.
    - dump_pre_spatial.
      reflexivity.
Qed.

Lemma proof_of_GET_SORTLIST_VALUE_return_wit_1 : GET_SORTLIST_VALUE_return_wit_1.
Proof.
    aggressive_pre_process.
    Goal_apply proof_of_GET_SORTLIST_VALUE_return_wit_1_split_goal_spatial.
Qed.

Lemma proof_of_GET_SORTLIST_VALUE_which_implies_wit_1_split_goal_spatial :
    GET_SORTLIST_VALUE_which_implies_wit_1_split_goal_spatial.
Proof.
    LLM_pre_process ltac:(int_auto).
    intros.
    unfold storesortedLinkNode.
    Intros y.
    rewrite !eval_addr_expr_spec in H.
    cbn in H.
    assert (sortList = y) by lia.
    subst y.
    repeat rewrite eval_addr_expr_spec.
    cbn. cancel.
Qed.

Lemma proof_of_GET_SORTLIST_VALUE_which_implies_wit_1 : GET_SORTLIST_VALUE_which_implies_wit_1.
Proof.
    aggressive_pre_process.
    Goal_apply proof_of_GET_SORTLIST_VALUE_which_implies_wit_1_split_goal_spatial.
Qed.

Lemma proof_of_SET_SORTLIST_VALUE_return_wit_1_split_goal_spatial :
    SET_SORTLIST_VALUE_return_wit_1_split_goal_spatial.
Proof.
    LLM_pre_process ltac:(int_auto).
    intros.
    unfold storesortedLinkNode.
    Exists sortList.
    split_pure_spatial.
    - cancel.
      repeat rewrite eval_addr_expr_spec.
      cbn. cancel.
    - dump_pre_spatial.
      reflexivity.
Qed.

Lemma proof_of_SET_SORTLIST_VALUE_return_wit_1 : SET_SORTLIST_VALUE_return_wit_1.
Proof.
    aggressive_pre_process.
    Goal_apply proof_of_SET_SORTLIST_VALUE_return_wit_1_split_goal_spatial.
Qed.

Lemma proof_of_SET_SORTLIST_VALUE_which_implies_wit_1_split_goal_spatial :
    SET_SORTLIST_VALUE_which_implies_wit_1_split_goal_spatial.
Proof.
    LLM_pre_process ltac:(int_auto).
    intros.
    unfold storesortedLinkNode.
    Intros y.
    rewrite !eval_addr_expr_spec in H.
    cbn in H.
    assert (sortList = y) by lia.
    subst y.
    repeat rewrite eval_addr_expr_spec.
    cbn. cancel.
Qed.

Lemma proof_of_SET_SORTLIST_VALUE_which_implies_wit_1 : SET_SORTLIST_VALUE_which_implies_wit_1.
Proof.
    aggressive_pre_process.
    Goal_apply proof_of_SET_SORTLIST_VALUE_which_implies_wit_1_split_goal_spatial.
Qed.
