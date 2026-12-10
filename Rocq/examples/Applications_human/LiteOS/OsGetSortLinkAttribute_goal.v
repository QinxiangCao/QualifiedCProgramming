From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.glob_vars_and_defs.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.Los_Verify_State_def.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.sortlink.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.dll.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.tick_backup.
Local Open Scope sac.
From SimpleC.EE.Applications_human Require Import los_sortlink_strategy_goal.
From SimpleC.EE.Applications_human Require Import los_sortlink_strategy_proof.

Module Specs.
Module OsGetSortLinkAttribute.
Definition default : naive_C_Rules.Spec ([i32],  * struct "SortLinkAttribute")%ctype :=
  fun F =>
ALL (u: Z),
HoareFun ([i32],  * struct "SortLinkAttribute")%ctype
  (fun type =>
  (“ (( &( "g_taskSortLink" ) ) <> 0) ”
  &&  “ (( &( "g_swtmrSortLink" ) ) <> 0) ”
  &&  “ (type = u) ”
  &&  emp))
  (fun type retval =>
(orp
  (“ (u <> 1) ”
  &&  “ (u <> 2) ”
  &&  “ (retval = 0) ”
  &&  “ (type = u) ”
  &&  emp)
(orp
  (“ (u = 2) ”
  &&  “ (retval = ( &( "g_swtmrSortLink" ) )) ”
  &&  “ (type = u) ”
  &&  emp)
  (“ (u = 1) ”
  &&  “ (retval = ( &( "g_taskSortLink" ) )) ”
  &&  “ (type = u) ”
  &&  emp))))
  F.
End OsGetSortLinkAttribute.
End Specs.

Module FnPtrSpec.
Module OsGetSortLinkAttribute.
Definition default : Assertion :=
  func_ptr_spec ( &( "OsGetSortLinkAttribute" ) ) Specs.OsGetSortLinkAttribute.default.
End OsGetSortLinkAttribute.
End FnPtrSpec.

(*----- Function OsGetSortLinkAttribute -----*)

Definition OsGetSortLinkAttribute_safety_wit_1 :=
forall (u: Z) (type: Z)  (PreH1 : (( &( "g_taskSortLink" ) ) <> 0)) (PreH2 : (( &( "g_swtmrSortLink" ) ) <> 0)) (PreH3 : (type = u)),
  ((( &( "type" ) )) # Int  |-> type)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition OsGetSortLinkAttribute_safety_wit_2 :=
forall (u: Z) (type: Z)  (PreH1 : (type <> 1)) (PreH2 : (( &( "g_taskSortLink" ) ) <> 0)) (PreH3 : (( &( "g_swtmrSortLink" ) ) <> 0)) (PreH4 : (type = u)),
  ((( &( "type" ) )) # Int  |-> type)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition OsGetSortLinkAttribute_safety_wit_3 :=
forall (u: Z) (type: Z)  (PreH1 : (type <> 2)) (PreH2 : (type <> 1)) (PreH3 : (( &( "g_taskSortLink" ) ) <> 0)) (PreH4 : (( &( "g_swtmrSortLink" ) ) <> 0)) (PreH5 : (type = u)),
  ((( &( "type" ) )) # Int  |-> type)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition OsGetSortLinkAttribute_return_wit_1 :=
forall (u: Z) (type: Z)  (PreH1 : (type <> 2)) (PreH2 : (type <> 1)) (PreH3 : (( &( "g_taskSortLink" ) ) <> 0)) (PreH4 : (( &( "g_swtmrSortLink" ) ) <> 0)) (PreH5 : (type = u)),
  TT && emp 
|--
  “ (u <> 1) ”
  &&  “ (u <> 2) ”
  &&  “ (0 = 0) ”
  &&  “ (type = u) ”
  &&  emp
.

Definition OsGetSortLinkAttribute_return_wit_2 :=
forall (u: Z) (type: Z)  (PreH1 : (type = 2)) (PreH2 : (type <> 1)) (PreH3 : (( &( "g_taskSortLink" ) ) <> 0)) (PreH4 : (( &( "g_swtmrSortLink" ) ) <> 0)) (PreH5 : (type = u)),
  TT && emp 
|--
  “ (u = 2) ”
  &&  “ (( &( "g_swtmrSortLink" ) ) = ( &( "g_swtmrSortLink" ) )) ”
  &&  “ (type = u) ”
  &&  emp
.

Definition OsGetSortLinkAttribute_return_wit_3 :=
forall (u: Z) (type: Z)  (PreH1 : (type = 1)) (PreH2 : (( &( "g_taskSortLink" ) ) <> 0)) (PreH3 : (( &( "g_swtmrSortLink" ) ) <> 0)) (PreH4 : (type = u)),
  TT && emp 
|--
  “ (u = 1) ”
  &&  “ (( &( "g_taskSortLink" ) ) = ( &( "g_taskSortLink" ) )) ”
  &&  “ (type = u) ”
  &&  emp
.

Module Type VC_Correct.

Include los_sortlink_Strategy_Correct.

Axiom proof_of_OsGetSortLinkAttribute_safety_wit_1 : OsGetSortLinkAttribute_safety_wit_1.
Axiom proof_of_OsGetSortLinkAttribute_safety_wit_2 : OsGetSortLinkAttribute_safety_wit_2.
Axiom proof_of_OsGetSortLinkAttribute_safety_wit_3 : OsGetSortLinkAttribute_safety_wit_3.
Axiom proof_of_OsGetSortLinkAttribute_return_wit_1 : OsGetSortLinkAttribute_return_wit_1.
Axiom proof_of_OsGetSortLinkAttribute_return_wit_2 : OsGetSortLinkAttribute_return_wit_2.
Axiom proof_of_OsGetSortLinkAttribute_return_wit_3 : OsGetSortLinkAttribute_return_wit_3.

End VC_Correct.
