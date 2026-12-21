From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2010.P1199 Require Export kingdoms_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2010.P1199.kingdoms_lib.
Module Export ProgramPredicates := kingdoms_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module three_kingdoms.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32], i32)%ctype :=
  fun F =>
ALL (a: (@list Z)),
HoareFun ([ * i32; i32], i32)%ctype
  (fun '((_ as strength), (_ as n)) =>
  (EX (k: Z) ,
  “ (4 <= n) ”
  &&  “ (n <= 500) ”
  &&  “ (n = (2 * k )) ”
  &&  “ (KingdomsMatrix a n ) ”
  &&  (IntArray.full strength (n * n ) a )))
  (fun '((_ as strength), (_ as n)) retval =>
  (“ (KingdomsSpec a n retval ) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 1000000000) ”
  &&  (IntArray.full strength (n * n ) a )))
  F.
End WithCEnv.
End three_kingdoms.
End Specs.

Module FnPtrSpec.
Module three_kingdoms.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "three_kingdoms" ) ) Specs.three_kingdoms.default.
End WithCEnv.
End three_kingdoms.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
