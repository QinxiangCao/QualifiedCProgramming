From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.QCP_demos_LLM Require Export CharPtrArray2D_c_program.
Import naive_C_Rules.
Module Export ProgramPredicates := CharPtrArray2D_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module check_dict_case.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ *  * i8; i32], i32)%ctype :=
  fun F =>
ALL (rows: (@list (@list Z))),
HoareFun ([ *  * i8; i32], i32)%ctype
  (fun '((_ as keys), (_ as dict_size)) =>
  (“ (0 <= dict_size) ”
  &&  “ (dict_size <= 100) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = dict_size) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < dict_size)) -> (((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) <= 100)) /\ (((@Znth Z) ((((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) - 1 )) (((@Znth (@list Z)) (k) (rows) ((@nil Z)))) (0)) = 0))) ”
  &&  “ forall (k : Z), forall (i : Z), (((((0 <= k) /\ (k < dict_size)) /\ (0 <= i)) /\ (i < (((@Zlength Z) (((@Znth (@list Z)) (k) (rows) ((@nil Z))))) - 1 ))) -> (((@Znth Z) (i) (((@Znth (@list Z)) (k) (rows) ((@nil Z)))) (0)) <> 0)) ”
  &&  (CharPtrArray2.full keys dict_size rows )))
  (fun '((_ as keys), (_ as dict_size)) retval =>
  ((CharPtrArray2.full keys dict_size rows )))
  F.
End WithCEnv.
End check_dict_case.
End Specs.

Module FnPtrSpec.
Module check_dict_case.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "check_dict_case" ) ) Specs.check_dict_case.default.
End WithCEnv.
End check_dict_case.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
