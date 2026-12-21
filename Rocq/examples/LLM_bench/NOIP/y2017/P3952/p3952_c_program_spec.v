From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2017.P3952 Require Export p3952_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2017.P3952.p3952_lib.
Module Export ProgramPredicates := p3952_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module judge_complexity.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32;  * i32;  * i32;  * i32;  * i32;  * i32], i32)%ctype :=
  fun F =>
ALL (vs: (@list Z)),
ALL (ls: (@list Z)),
ALL (hs: (@list Z)),
ALL (initial_vars: (@list Z)),
ALL (initial_ranks: (@list Z)),
HoareFun ([i32; i32;  * i32;  * i32;  * i32;  * i32;  * i32], i32)%ctype
  (fun '((_ as lines), ((_ as claimed), ((_ as variables), ((_ as lower), ((_ as upper), ((_ as stack_vars), (_ as stack_ranks))))))) =>
  (“ (p3952_input lines claimed vs ls hs ) ”
  &&  (IntArray.full variables lines vs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full stack_vars lines initial_vars )
  **  (IntArray.full stack_ranks lines initial_ranks )))
  (fun '((_ as lines), ((_ as claimed), ((_ as variables), ((_ as lower), ((_ as upper), ((_ as stack_vars), (_ as stack_ranks))))))) retval =>
  (EX (out_vars: (@list Z))  (out_ranks: (@list Z)) ,
  “ (retval = (p3952_result (vs) (ls) (hs) (claimed))) ”
  &&  (IntArray.full variables lines vs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full stack_vars lines out_vars )
  **  (IntArray.full stack_ranks lines out_ranks )))
  F.
End WithCEnv.
End judge_complexity.
Module active_variable.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (values: (@list Z)),
HoareFun ([ * i32; i32; i32; i32], i32)%ctype
  (fun '((_ as stack_vars), ((_ as capacity), ((_ as depth), (_ as key)))) =>
  (“ (1 <= capacity) ”
  &&  “ (capacity <= 100) ”
  &&  “ (0 <= depth) ”
  &&  “ (depth <= capacity) ”
  &&  (IntArray.full stack_vars capacity values )))
  (fun '((_ as stack_vars), ((_ as capacity), ((_ as depth), (_ as key)))) retval =>
  (“ (retval = (p3952_contains (values) (depth) (key))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 1) ”
  &&  (IntArray.full stack_vars capacity values )))
  F.
End WithCEnv.
End active_variable.
End Specs.

Module FnPtrSpec.
Module judge_complexity.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "judge_complexity" ) ) Specs.judge_complexity.default.
End WithCEnv.
End judge_complexity.
Module active_variable.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "active_variable" ) ) Specs.active_variable.default.
End WithCEnv.
End active_variable.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
