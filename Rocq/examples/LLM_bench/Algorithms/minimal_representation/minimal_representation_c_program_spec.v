From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Algorithms.minimal_representation Require Export minimal_representation_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.minimal_representation.minimal_representation_lib.
Module Export ProgramPredicates := minimal_representation_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module minimal_representation.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32;  * i32], i32)%ctype :=
  fun F =>
ALL (l: (@list Z)),
ALL (best: Z),
HoareFun ([ * i32; i32;  * i32], i32)%ctype
  (fun '((_ as a), ((_ as n), (_ as out))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (0 <= best) ”
  &&  “ (best < n) ”
  &&  “ (MRFirstMinimalRotationAt l best ) ”
  &&  (IntArray.full a n l )
  **  (IntArray.undef_full out n )))
  (fun '((_ as a), ((_ as n), (_ as out))) retval =>
  (“ (MRFirstMinimalRotationAt l retval ) ”
  &&  (IntArray.full a n l )
  **  (IntArray.full out n (MRRotation (l) (retval)) )))
  F.
End WithCEnv.
End minimal_representation.
End Specs.

Module FnPtrSpec.
Module minimal_representation.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "minimal_representation" ) ) Specs.minimal_representation.default.
End WithCEnv.
End minimal_representation.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
