From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.LiteOS Require Import List_Add_goal.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.glob_vars_and_defs.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.sortlink.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.dll.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.tick_backup.
Local Open Scope sac.

From SimpleC.EE.Applications_human.LiteOS Require Import List_Add_c_program.

Lemma proof_of_LOS_ListAdd_return_wit_1_split_goal_spatial :
  LOS_ListAdd_return_wit_1_split_goal_spatial.
Proof.
    LLM_pre_process ltac:(int_auto).
    intros.
    unfold dllseg_shift.
    Exists node.
    split_pure_spatial.
    - simpl.
      cancel (storeA node a).
      cancel (&( node # struct "LOS_DL_LIST" ->ₛ "pstPrev") # Ptr |-> list_2).
      cancel (&( list_2 # struct "LOS_DL_LIST" ->ₛ "pstNext") # Ptr |-> node).
    - split_pures.
      + dump_pre_spatial.
        reflexivity.
      + dump_pre_spatial.
        reflexivity.
Qed.

Lemma proof_of_LOS_ListAdd_return_wit_1 : LOS_ListAdd_return_wit_1.
Proof.
    aggressive_pre_process.
    Goal_apply proof_of_LOS_ListAdd_return_wit_1_split_goal_spatial.
Qed.

Lemma proof_of_LOS_ListTailInsert_return_wit_1 : LOS_ListTailInsert_return_wit_1.
Proof. 
    LLM_pre_process ltac:(int_auto).
    intros.
    unfold store_dll.
    sep_apply(dllseg_shift_concat storeA list_2 list_pstPrev node).
    sep_apply(dllseg_shift_to_dllseg storeA).
    Intros x.
    Exists x node.
    cancel.
Qed. 


Lemma proof_of_LOS_ListTailInsert_which_implies_wit_1 : LOS_ListTailInsert_which_implies_wit_1.
Proof. 
    LLM_pre_process ltac:(int_auto).
    intros.
    unfold store_dll.
    Intros h pt.
    pose proof dllseg_to_dllseg_shift storeA h list_2 list_2 pt.
    sep_apply H.
    Exists pt.
    cancel.
    cancel (&( pt # struct "LOS_DL_LIST" ->ₛ "pstNext") # Ptr |-> list_2).
Qed. 

Lemma proof_of_LOS_ListAdd_low_level_spec_entail_high_level_spec : LOS_ListAdd_low_level_spec_entail_high_level_spec.
Proof. 
    LLM_pre_process ltac:(int_auto).
    Intros un pu.
    Exists A storeA1 a.
    unfold store_dll at 1.
    Intros h pt.
    Exists h un pu.
    sep_apply(dllseg_to_dllseg_shift_rev storeA1).
    cancel.
    rewrite <- derivable1_wand_sepcon_adjoint.
    unfold store_dll.
    sep_apply(dllseg_shift_to_dllseg_shift_rev storeA1).
    Intros x.
    sep_apply (dllseg_shift_rev_concat storeA1).
    assert(H:(({| data := a; ptr := node |} :: nil) ++ l)=({| data := a; ptr := node |} :: l)) by (auto).
    rewrite H.
    sep_apply (dllseg_shift_rev_to_dllseg storeA1 x list_2 list_2 ).
    Intros py.
    Exists x py.
    cancel.
Qed.
