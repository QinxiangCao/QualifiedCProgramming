From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2012.P1077 Require Export flower_arrangement_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2012.P1077.flower_arrangement_lib.
Module Export ProgramPredicates := flower_arrangement_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module flower_arrangement.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32;  * i32;  * i32], i32)%ctype :=
  fun F =>
ALL (a: (@list Z)),
HoareFun ([i32; i32;  * i32;  * i32], i32)%ctype
  (fun '((_ as n), ((_ as m), ((_ as limits), (_ as dp)))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (((@Zlength Z) (a)) = n) ”
  &&  “ (FlowerCapsBounded a ) ”
  &&  (IntArray.full limits n a )
  **  (IntArray.undef_full dp (m + 1 ) )))
  (fun '((_ as n), ((_ as m), ((_ as limits), (_ as dp)))) retval =>
  (EX (d: (@list Z)) ,
  “ (retval = ((FlowerCount (a) (m)) % ( 1000007 ) )) ”
  &&  (IntArray.full limits n a )
  **  (IntArray.full dp (m + 1 ) d )))
  F.
End WithCEnv.
End flower_arrangement.
End Specs.

Module FnPtrSpec.
Module flower_arrangement.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "flower_arrangement" ) ) Specs.flower_arrangement.default.
End WithCEnv.
End flower_arrangement.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
