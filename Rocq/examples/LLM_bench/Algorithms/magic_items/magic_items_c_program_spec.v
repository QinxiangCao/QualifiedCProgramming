From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Algorithms.magic_items Require Export magic_items_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.magic_items.magic_items_lib.
Module Export ProgramPredicates := magic_items_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module magic_items.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32;  * i32;  * i32], i32)%ctype :=
  fun F =>
ALL (al: (@list Z)),
ALL (bl: (@list Z)),
HoareFun ([i32; i32;  * i32;  * i32], i32)%ctype
  (fun '((_ as n), ((_ as c), ((_ as a), (_ as b)))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 5000) ”
  &&  “ ((@Forall Z) (Z.le (1)) al ) ”
  &&  “ ((@Forall2 Z Z) Z.le al bl ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) bl ) ”
  &&  (IntArray.full a n al )
  **  (IntArray.full b n bl )))
  (fun '((_ as n), ((_ as c), ((_ as a), (_ as b)))) retval =>
  (“ (MaximumMagicRevenue c al bl retval ) ”
  &&  (IntArray.full a n al )
  **  (IntArray.full b n bl )))
  F.
End WithCEnv.
End magic_items.
End Specs.

Module FnPtrSpec.
Module magic_items.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "magic_items" ) ) Specs.magic_items.default.
End WithCEnv.
End magic_items.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
