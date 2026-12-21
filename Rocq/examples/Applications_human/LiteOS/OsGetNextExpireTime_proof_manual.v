From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.LiteOS Require Import OsGetNextExpireTime_goal.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.glob_vars_and_defs.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.Los_Verify_State_def.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.sortlink.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.dll.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.tick_backup.
Local Open Scope sac.

#[local] Existing Instance OsGetNextExpireTime_c_program.ProgramCEnv.


Lemma proof_of_OsGetNextExpireTime_return_wit_2_split_goal_1 :
    OsGetNextExpireTime_return_wit_2_split_goal_1.
Proof.
    LLM_pre_process ltac:(int_auto).
    intros.
    rewrite PreH3 in PreH1.
    rewrite PreH2 in PreH1.
    subst retval retval_2.
    unfold getminExpireTime.
    intros.
    remember (getFirstNodeExpireTime l1 startTime0 tickPrecision) as x.
    remember (getFirstNodeExpireTime l2 startTime0 tickPrecision) as y.
    assert (H_ltb : (x <? y)%Z = true) by (apply Z.ltb_lt; exact PreH1).
    rewrite H_ltb.
    lia.
Qed.

Lemma proof_of_OsGetNextExpireTime_return_wit_2 : OsGetNextExpireTime_return_wit_2.
Proof.
    aggressive_pre_process.
    Goal_apply proof_of_OsGetNextExpireTime_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_OsGetNextExpireTime_return_wit_1_split_goal_1 :
    OsGetNextExpireTime_return_wit_1_split_goal_1.
Proof.
    LLM_pre_process ltac:(int_auto).
    intros.
    rewrite PreH3 in PreH1.
    rewrite PreH2 in PreH1.
    subst retval_2 retval.
    unfold getminExpireTime.
    intros.
    remember (getFirstNodeExpireTime l1 startTime0 tickPrecision) as x.
    remember (getFirstNodeExpireTime l2 startTime0 tickPrecision) as y.
    assert (H_le : y <= x) by (apply Z.ge_le; exact PreH1).
    assert (H_ltb : (x <? y)%Z = false) by (apply Z.ltb_ge; exact H_le).
    rewrite H_ltb.
    lia.
Qed.

Lemma proof_of_OsGetNextExpireTime_return_wit_1 : OsGetNextExpireTime_return_wit_1.
Proof.
    aggressive_pre_process.
    Goal_apply proof_of_OsGetNextExpireTime_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_GetSortLinkNextExpireTime_highSpec_entail_swmtrSpec : GetSortLinkNextExpireTime_highSpec_entail_swmtrSpec.
Proof. 
    unfold GetSortLinkNextExpireTime_highSpec_entail_swmtrSpec.
    LLM_pre_process ltac:(int_auto).
    intros.
    Exists Z.
    Exists (fun (p : addr) (swmtrID : glob_vars_and_defs.SwtmrID) =>
   “ p = timer_sort_link sg swmtrID ” &&
   emp) l.
   unfold store_swtmr_sorted_dll.
   Intros y.
   rewrite H.
   unfold glob_vars_and_defs.SwtmrID. unfold SwtmrID.
   cancel.
   rewrite H0.
   simpl eval_addr_expr.
   match goal with
   | |- ?P |-- ?P ** _ => cancel P
   end.
   Intros_r retval.
    rewrite <- derivable1_wand_sepcon_adjoint.
   Intros.
   rewrite H1.
   csimpl.
   cancel.
   Exists (&( "g_swtmrSortLink")).
   csimpl.
   split_pure_spatial.
   - repeat rewrite eval_addr_expr_spec. cbn. cancel.
   - split_pures; dump_pre_spatial; reflexivity.
Qed.

Lemma proof_of_GetSortLinkNextExpireTime_highSpec_entail_taskSpec : GetSortLinkNextExpireTime_highSpec_entail_taskSpec.
Proof. 
    unfold GetSortLinkNextExpireTime_highSpec_entail_taskSpec.
    LLM_pre_process ltac:(int_auto).
    intros.
    Exists Z (fun (p : addr) (taskID : glob_vars_and_defs.TaskID) =>
   “ p = task_sort_link sg taskID ” &&
   emp) l.
   unfold store_task_sorted_dll.
   rewrite H.
   csimpl.
   unfold glob_vars_and_defs.TaskID.
   cancel.
   Intros y.
   rewrite H0.
   csimpl.
   simpl eval_addr_expr.
   cancel.
   Intros_r retval.
    rewrite <- derivable1_wand_sepcon_adjoint.
   Intros.
   rewrite H1.
   csimpl.
   cancel.
   Exists y.
   cancel.
   rewrite H0.
   csimpl.
   split_pure_spatial.
   - repeat rewrite eval_addr_expr_spec. cbn. cancel.
   - split_pures; dump_pre_spatial; reflexivity.
Qed.
