From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.LiteOS Require Import OsSortLinkResponseTimeConvertFreq_goal.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.glob_vars_and_defs.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.Los_Verify_State_def.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.sortlink.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.dll.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.tick_backup.
Local Open Scope sac.

Lemma proof_of_SortLinkNodeTimeUpdate_highSpec_entail_swmtrSpec : SortLinkNodeTimeUpdate_highSpec_entail_swmtrSpec.
Proof. 
   LLM_pre_process ltac:(int_auto).
   unfold store_swtmr_sorted_dll. 
   Intros y. subst y.
   Exists Z.
   Exists n (fun (p : addr) (swmtrID : SwtmrID) => “ p = &(((sg).(g_swtmrCBArray) # ("SWTMR_CTRL_S") + swmtrID % 5) ->ₛ "stSortList") ” && emp) l.
   cancel.
   rewrite H0.
   unfold glob_vars_and_defs.SwtmrID.
   csimpl.
   cancel.
   unfold SwtmrID.
   split_pure_spatial.
   - cancel (store_sorted_dll
       (fun (p : addr) (swmtrID : Z) =>
        “ p =
          &(
          ((sg).(g_swtmrCBArray) # ("SWTMR_CTRL_S") + swmtrID % 5)
          ->ₛ "stSortList") ” && emp)
       &( &( "g_swtmrSortLink") ->ₛ "sortLink") l).
     cancel (&( "g_sysClock") # UInt64 |-> n).
     rewrite <- derivable1_wand_sepcon_adjoint.
     Exists (&( "g_swtmrSortLink")).
     csimpl.
     split_pure_spatial.
     + cancel.
     + dump_pre_spatial.
       reflexivity.
   - dump_pre_spatial.
     exact H.
Qed. 

Lemma proof_of_SortLinkNodeTimeUpdate_highSpec_entail_taskSpec : SortLinkNodeTimeUpdate_highSpec_entail_taskSpec.
Proof. 
   LLM_pre_process ltac:(int_auto).
   unfold store_task_sorted_dll.
   Intros y. subst y.
   Exists Z.
   Exists n (fun (p : addr) (taskID : glob_vars_and_defs.TaskID) =>
    “ p = &( ((glob_vars_and_defs.g_taskCBArray sg) # "LosTaskCB" + taskID) ->ₛ "sortList") ” &&
    emp) l.
   cancel.
   rewrite H0.
   unfold glob_vars_and_defs.TaskID.
   csimpl.
   split_pure_spatial.
   - cancel (store_sorted_dll
       (fun (p : addr) (taskID : glob_vars_and_defs.TaskID) =>
        “ p = &(
          ((glob_vars_and_defs.g_taskCBArray sg) # "LosTaskCB" + taskID)
          ->ₛ "sortList") ” && emp)
       &( &( "g_taskSortLink") ->ₛ "sortLink") l).
     cancel (&( "g_sysClock") # UInt64 |-> n).
     rewrite <- derivable1_wand_sepcon_adjoint.
     Exists (&( "g_taskSortLink")).
     csimpl.
     split_pure_spatial.
     + cancel.
     + dump_pre_spatial.
       reflexivity.
   - dump_pre_spatial.
     exact H.
Qed.
