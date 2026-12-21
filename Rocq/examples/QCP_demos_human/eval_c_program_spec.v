From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.QCP_demos_human Require Export eval_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_human.eval_lib.
Module Export ProgramPredicates := eval_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module eval.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_eval_S4 : @RecordLayoutAnonymous_eval_S4 CEnv eval_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_eval_S3 : @RecordLayoutAnonymous_eval_S3 CEnv eval_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_eval_S2 : @RecordLayoutAnonymous_eval_S2 CEnv eval_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_eval_S1 : @RecordLayoutAnonymous_eval_S1 CEnv eval_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutexpr : @RecordLayoutexpr CEnv eval_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_eval_U1 : @RecordLayoutAnonymous_eval_U1 CEnv eval_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "expr";  * i32], i32)%ctype :=
  fun F =>
ALL (e0: expr),
ALL (l: (@list Z)),
HoareFun ([ * struct "expr";  * i32], i32)%ctype
  (fun '((_ as e), (_ as var_value)) =>
  (“ (safe_eval e0 l ) ”
  &&  (store_expr e e0 )
  **  (IntArray.full var_value 100 l )))
  (fun '((_ as e), (_ as var_value)) retval =>
  (“ (retval = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0 )
  **  (IntArray.full var_value 100 l )))
  F.
End WithCEnv.
End eval.
End Specs.

Module FnPtrSpec.
Module eval.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_eval_S4 : @RecordLayoutAnonymous_eval_S4 CEnv eval_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_eval_S3 : @RecordLayoutAnonymous_eval_S3 CEnv eval_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_eval_S2 : @RecordLayoutAnonymous_eval_S2 CEnv eval_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_eval_S1 : @RecordLayoutAnonymous_eval_S1 CEnv eval_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutexpr : @RecordLayoutexpr CEnv eval_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_eval_U1 : @RecordLayoutAnonymous_eval_U1 CEnv eval_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "eval" ) ) Specs.eval.default.
End WithCEnv.
End eval.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_eval_S4 : @RecordLayoutAnonymous_eval_S4 CEnv eval_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_eval_S3 : @RecordLayoutAnonymous_eval_S3 CEnv eval_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_eval_S2 : @RecordLayoutAnonymous_eval_S2 CEnv eval_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_eval_S1 : @RecordLayoutAnonymous_eval_S1 CEnv eval_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutexpr : @RecordLayoutexpr CEnv eval_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_eval_U1 : @RecordLayoutAnonymous_eval_U1 CEnv eval_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
