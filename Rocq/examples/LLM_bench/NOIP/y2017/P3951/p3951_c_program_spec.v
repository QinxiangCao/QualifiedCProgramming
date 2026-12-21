From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2017.P3951 Require Export p3951_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2017.P3951.p3951_lib.
Module Export ProgramPredicates := p3951_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module largest_unpayable.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i64; i64], i64)%ctype :=
  fun F =>
HoareFun ([i64; i64], i64)%ctype
  (fun '((_ as first), (_ as second)) =>
  (“ (1 <= first) ”
  &&  “ (first <= 1000000000) ”
  &&  “ (1 <= second) ”
  &&  “ (second <= 1000000000) ”
  &&  “ (ValidCoins first second ) ”
  &&  emp))
  (fun '((_ as first), (_ as second)) retval =>
  (“ (LargestUnpayable first second retval ) ”
  &&  “ (retval = (((first * second ) - first ) - second )) ”
  &&  emp))
  F.
End WithCEnv.
End largest_unpayable.
End Specs.

Module FnPtrSpec.
Module largest_unpayable.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "largest_unpayable" ) ) Specs.largest_unpayable.default.
End WithCEnv.
End largest_unpayable.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
