From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.LiteOS Require Import OsSortLinkResponseTimeConvertFreq_goal.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.glob_vars_and_defs.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.Los_Verify_State_def.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.sortlink.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.dll.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.tick_backup.
Local Open Scope sac.

#[local] Existing Instance OsSortLinkResponseTimeConvertFreq_c_program.ProgramCEnv.

Lemma proof_of_SortLinkNodeTimeUpdate_highSpec_entail_swmtrSpec : SortLinkNodeTimeUpdate_highSpec_entail_swmtrSpec.
Proof. 
   LLM_pre_process ltac:(int_auto).
   unfold store_swtmr_sorted_dll. 
   Intros y. subst y.
   Exists Z.
   Exists n (fun (p : addr) (swmtrID : SwtmrID) => “ p = timer_sort_link sg swmtrID ” && emp) l.
   cancel.
   rewrite H0.
   unfold glob_vars_and_defs.SwtmrID.
   csimpl.
   cancel.
   unfold SwtmrID.
   simpl eval_addr_expr.
   split_pure_spatial.
   - cancel (store_sorted_dll
       (fun (p : addr) (swmtrID : Z) =>
        “ p =
          timer_sort_link sg swmtrID ” && emp)
       (&( "g_swtmrSortLink") + 0)%Z l).
     cancel (&( "g_sysClock") # UInt64 |-> n).
     rewrite <- derivable1_wand_sepcon_adjoint.
     Exists (&( "g_swtmrSortLink")).
     csimpl.
     split_pure_spatial.
     + repeat rewrite eval_addr_expr_spec. cbn. cancel.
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
    “ p = task_sort_link sg taskID ” &&
    emp) l.
   cancel.
   rewrite H0.
   unfold glob_vars_and_defs.TaskID.
   csimpl.
   simpl eval_addr_expr.
   split_pure_spatial.
   - cancel (store_sorted_dll
       (fun (p : addr) (taskID : glob_vars_and_defs.TaskID) =>
        “ p = task_sort_link sg taskID ” && emp)
       (&( "g_taskSortLink") + 0)%Z l).
     cancel (&( "g_sysClock") # UInt64 |-> n).
     rewrite <- derivable1_wand_sepcon_adjoint.
     Exists (&( "g_taskSortLink")).
     csimpl.
     split_pure_spatial.
     + repeat rewrite eval_addr_expr_spec. cbn. cancel.
     + dump_pre_spatial.
       reflexivity.
   - dump_pre_spatial.
     exact H.
Qed.
