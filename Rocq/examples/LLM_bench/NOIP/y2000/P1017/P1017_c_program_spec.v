From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2000.P1017 Require Export P1017_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_lib.
Module Export ProgramPredicates := P1017_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module P1017.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32;  * i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32;  * i32], i32)%ctype
  (fun '((_ as n), ((_ as base), (_ as digits))) =>
  (“ ((-37336) <= n) ”
  &&  “ (n <= 37336) ”
  &&  “ ((-20) <= base) ”
  &&  “ (base <= (-2)) ”
  &&  (IntArray.full_shape digits 32 )))
  (fun '((_ as n), ((_ as base), (_ as digits))) retval =>
  (EX (contents: (@list Z)) ,
  “ (NegativeBaseRepresentation n base ((@sublist Z) (0) (retval) (contents)) ) ”
  &&  (IntArray.full digits 32 contents )))
  F.
End WithCEnv.
End P1017.
End Specs.

Module FnPtrSpec.
Module P1017.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "P1017" ) ) Specs.P1017.default.
End WithCEnv.
End P1017.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
