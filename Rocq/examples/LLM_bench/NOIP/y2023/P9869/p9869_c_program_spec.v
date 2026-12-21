From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2023.P9869 Require Export p9869_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2023.P9869.p9869_lib.
Module Export ProgramPredicates := p9869_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module minimum_unknown_count.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32;  * i32;  * i32;  * i32;  * i32;  * i32], i32)%ctype :=
  fun F =>
ALL (targets: (@list Z)),
ALL (encoded: (@list Z)),
ALL (initial_expressions: (@list Z)),
ALL (initial_states: (@list Z)),
ALL (initial_path: (@list Z)),
HoareFun ([i32; i32;  * i32;  * i32;  * i32;  * i32;  * i32], i32)%ctype
  (fun '((_ as variable_count), ((_ as instruction_count), ((_ as destinations), ((_ as operands), ((_ as expressions), ((_ as states), (_ as path))))))) =>
  (“ (1 <= variable_count) ”
  &&  “ (variable_count <= 100000) ”
  &&  “ (1 <= instruction_count) ”
  &&  “ (instruction_count <= 100000) ”
  &&  “ forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 )))) ”
  &&  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) initial_expressions )
  **  (IntArray.full states (variable_count + 1 ) initial_states )
  **  (IntArray.full path variable_count initial_path )))
  (fun '((_ as variable_count), ((_ as instruction_count), ((_ as destinations), ((_ as operands), ((_ as expressions), ((_ as states), (_ as path))))))) retval =>
  (EX (expr_values: (@list Z))  (state_values: (@list Z))  (path_values: (@list Z)) ,
  “ (MinimumUnknownFixedPoint variable_count instruction_count targets encoded retval ) ”
  &&  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )))
  F.
End WithCEnv.
End minimum_unknown_count.
End Specs.

Module FnPtrSpec.
Module minimum_unknown_count.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "minimum_unknown_count" ) ) Specs.minimum_unknown_count.default.
End WithCEnv.
End minimum_unknown_count.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
