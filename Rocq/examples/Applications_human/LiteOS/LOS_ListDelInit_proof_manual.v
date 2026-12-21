From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.LiteOS Require Import LOS_ListDelInit_goal.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.sortlink.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.dll.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.tick_backup.
Local Open Scope sac.

From SimpleC.EE.Applications_human.LiteOS Require Import LOS_ListDelInit_c_program.

Lemma proof_of_LOS_ListDelInit_return_wit_1_split_goal_spatial :
  LOS_ListDelInit_return_wit_1_split_goal_spatial.
Proof.
    LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_LOS_ListDelInit_return_wit_1 : LOS_ListDelInit_return_wit_1.
Proof.
    aggressive_pre_process.
    Goal_apply proof_of_LOS_ListDelInit_return_wit_1_split_goal_spatial.
Qed.

Lemma proof_of_LOS_ListDelete_low_level_spec_entail_mid_level_spec : LOS_ListDelete_low_level_spec_entail_mid_level_spec.
Proof.
    LLM_pre_process ltac:(int_auto).
    unfold store_dll. Intros h pt.
    sep_apply (dllseg_split (A := A)).
    cbn [DllPredicates.dllseg glob_vars_and_defs.DLL.ptr glob_vars_and_defs.DLL.data].
    Intros y py z. subst.
    fold (dllseg storeA1 z node p pt l2).
    sep_apply (dllseg_to_dllseg_shift_rev storeA1 z node p pt l2).
    sep_apply (dllseg_to_dllseg_shift (A := A)).
    Exists A storeA1 a py z.
    cancel (&( node # struct "LOS_DL_LIST" ->ₛ "pstNext") # Ptr |-> z).
    cancel (&( z # struct "LOS_DL_LIST" ->ₛ "pstPrev") # Ptr |-> node).
    cbn [DllPredicates.dllseg_shift glob_vars_and_defs.DLL.ptr glob_vars_and_defs.DLL.data].
    Exists node.
    split_pure_spatial.
    - cancel (storeA1 node a).
      cancel (&( node # struct "LOS_DL_LIST" ->ₛ "pstPrev") # Ptr |-> py).
      cancel (&( py # struct "LOS_DL_LIST" ->ₛ "pstNext") # Ptr |-> node).
      rewrite <- derivable1_wand_sepcon_adjoint.
      sep_apply (dllseg_shift_to_dllseg (A := A)). Intros x.
      sep_apply (dllseg_shift_rev_to_dllseg (A := A)). Intros py0.
      sep_apply (dllseg_concat storeA1 x).
      Exists x py0.
      cancel (&( p # struct "LOS_DL_LIST" ->ₛ "pstPrev") # Ptr |-> py0).
      cancel (&( p # struct "LOS_DL_LIST" ->ₛ "pstNext") # Ptr |-> x).
      cancel (dllseg storeA1 x p p py0
        (l1 ++ l2)).
      cancel (&( node # struct "LOS_DL_LIST" ->ₛ "pstNext") # Ptr |->_).
      cancel (&( node # struct "LOS_DL_LIST" ->ₛ "pstPrev") # Ptr |->_).
      cancel (storeA1 node a).
    - split_pures; dump_pre_spatial; auto.
Qed.
