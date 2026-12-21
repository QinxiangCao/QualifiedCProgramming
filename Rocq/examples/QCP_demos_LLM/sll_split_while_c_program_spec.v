From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.QCP_demos_LLM Require Export sll_split_while_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.sll_lib.
From SimpleC.Verification Require Import SafeExecPrelude.
Require Import SimpleC.EE.QCP_demos_LLM.sll_merge_rel_lib.
Module Export ProgramPredicates := sll_split_while_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module split_while.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_split_while_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : naive_C_Rules.Spec ([ * struct "list";  *  * struct "list";  *  * struct "list"], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
ALL (X: (((@list Z) * (@list Z)) -> (unit -> Prop))),
ALL (pv: Z),
ALL (qv: Z),
HoareFun ([ * struct "list";  *  * struct "list";  *  * struct "list"], void)%ctype
  (fun '((_ as x), ((_ as p), (_ as q))) =>
  (“ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l) ((@nil Z)) ((@nil Z))) X ) ”
  &&  ((p) # Ptr  |-> pv)
  **  ((q) # Ptr  |-> qv)
  **  (sll x l )
  **  (sll pv (@nil Z) )
  **  (sll qv (@nil Z) )))
  (fun '((_ as x), ((_ as p), (_ as q))) (_ : unit) =>
  (EX (s1: (@list Z))  (s2: (@list Z))  (pv': Z)  (qv': Z) ,
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z))) ((maketuple (s1) (s2)))) X ) ”
  &&  ((p) # Ptr  |-> pv')
  **  ((q) # Ptr  |-> qv')
  **  (sll pv' s1 )
  **  (sll qv' s2 )))
  F.
End WithCEnv.
End split_while.
End Specs.

Module FnPtrSpec.
Module split_while.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_split_while_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "split_while" ) ) Specs.split_while.low_level_spec.
End WithCEnv.
End split_while.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv sll_split_while_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
